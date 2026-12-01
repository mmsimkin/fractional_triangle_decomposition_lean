import FractionalTriangleDecomposition.WheelLayers
import FractionalTriangleDecomposition.HubFan

/-! # Counting the source edges of the injective wheel layers

The ordered paths below retain every individual embedding and its product of
reciprocal rooting counts. The terminal count fixes the last source edge.
Vertex balance cancels the part of the count constant on neighbors of its
fixed endpoint, as in (6.18) and the colored extension estimates.
-/

namespace FractionalTriangleDecomposition

open Finset
open scoped Classical
noncomputable section

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

namespace Pinwheel

structure WheelFamily (G : SimpleGraph V) (P : Type u) where
  paths : Finset P
  root : P → G.Dart
  factor : P → ℝ
  used : P → Finset V

namespace WheelFamily

variable {P : Type u} (s : WheelFamily G P)

def value (w : Triangle G → ℝ) : ℝ :=
  ∑ p ∈ s.paths, s.factor p * wheelError G w (dartEdge (s.root p))

def child (i : Fin 7) (ok : Bool) : WheelFamily G (P × Pinwheel G) where
  paths := children s.paths s.root (fun p ψ => if ok then fresh (s.root p) (s.used p) ψ
    else ¬fresh (s.root p) (s.used p) ψ)
  root := fun z => sourceDart z.2 i
  factor := childFactor s.factor i
  used := fun z => s.used z.1 ∪ Finset.univ.image z.2.val

theorem expansion (w : Triangle G → ℝ) (hne : ∀ e : Edge G, (copiesOver G e).Nonempty) :
    s.value (adjust G w) = 2 * ∑ i : Fin 7, layerSign i * (s.child i true).value w +
      2 * ∑ i : Fin 7, layerSign i * (s.child i false).value w := by
  simpa [value, child, branchSum] using
    expand_layer s.paths s.root s.factor s.used w (fun p _ => hne (dartEdge (s.root p)))

def mass : ℝ := ∑ p ∈ s.paths, |s.factor p|

theorem abs_value_le_mass (w : Triangle G → ℝ) {D : ℝ}
    (he : ∀ e, |wheelError G w e| ≤ D) : |s.value w| ≤ s.mass * D := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  unfold mass
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun p _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (he _) (abs_nonneg _)

/-- Orient the orange/free endpoint as the head. The underlying source edge
and hence its discrepancy are independent of this choice. -/
def ends (flip : Bool) (p : P) : G.Dart := if flip then (s.root p).symm else s.root p

omit [Fintype V] in
theorem ends_edge (flip : Bool) (p : P) : dartEdge (s.ends flip p) = dartEdge (s.root p) := by
  cases flip
  · rfl
  · apply Subtype.ext; exact (s.root p).edge_symm

/-- The unweighted number of layered embeddings mapping the ordered source
edge to `uv`. -/
def sourceCount (flip : Bool) (uv : V × V) : ℕ :=
  (s.paths.filter (fun p => (s.ends flip p).toProd = uv)).card

def neighborMean (flip : Bool) (u : V) : ℝ :=
  (∑ x ∈ G.neighborFinset u, (s.sourceCount flip (u,x) : ℝ)) / G.degree u

def expectedOnStar (flip : Bool) (uv : V × V) : ℝ :=
  if G.Adj uv.1 uv.2 then s.neighborMean flip uv.1 else 0

def countDeviation (flip : Bool) : ℝ :=
  ∑ uv : V × V, |(s.sourceCount flip uv : ℝ) - s.expectedOnStar flip uv|

theorem unweighted_sum_source (δ : Edge G → ℝ) (flip : Bool) :
    (∑ p ∈ s.paths, δ (dartEdge (s.root p))) =
      ∑ uv : V × V, s.sourceCount flip uv * discrepancyAt δ uv.1 uv.2 := by
  let f := fun p => (s.ends flip p).toProd
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
    (fun (p : P) (_ : p ∈ s.paths) => Finset.mem_univ (f p))]
  apply Finset.sum_congr rfl
  intro uv _
  unfold sourceCount
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr _ ?_
  · ext p
    simp [f]
  · intro p hp
    have h := (Finset.mem_filter.mp hp).2
    change (s.ends flip p).toProd = uv at h
    subst uv
    rw [← s.ends_edge flip p, discrepancyAt, dif_pos (s.ends flip p).adj]
    rfl

theorem expected_sum_zero (w : Triangle G → ℝ) (hw : VertexBalanced G w) (flip : Bool) :
    ∑ uv : V × V, s.expectedOnStar flip uv * discrepancyAt (wheelError G w) uv.1 uv.2 = 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro u _
  calc
    _ = s.neighborMean flip u * ∑ x ∈ G.neighborFinset u, discrepancyAt (wheelError G w) u x := by
      rw [Finset.mul_sum, Finset.sum_subset (Finset.subset_univ (G.neighborFinset u))]
      · apply Finset.sum_congr rfl
        intro x _
        by_cases h : G.Adj u x <;> simp [expectedOnStar, discrepancyAt, h]
      · intro x _ hx
        have hh : ¬G.Adj u x := by simpa using hx
        simp [discrepancyAt,hh]
    _ = 0 := by rw [discrepancyAt_balanced w hw]; simp

theorem abs_unweighted_le (w : Triangle G → ℝ) (hw : VertexBalanced G w) (flip : Bool)
    {D : ℝ} (hD : 0 ≤ D) (he : ∀ e, |wheelError G w e| ≤ D) :
    |∑ p ∈ s.paths, wheelError G w (dartEdge (s.root p))| ≤ s.countDeviation flip * D := by
  rw [s.unweighted_sum_source _ flip, ← sub_zero (∑ uv : V × V, _),
    ← s.expected_sum_zero w hw flip, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [countDeviation, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro uv _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold discrepancyAt
  split
  · exact he _
  · simpa using hD

/-- Replacing each denominator product by its main term gives an absolute
error controlled by the number of paths, as in (6.17). -/
def terminalCost (μ : ℝ) : ℝ :=
  (∑ p ∈ s.paths, |s.factor p - μ|) +
    |μ| * min (s.countDeviation false) (s.countDeviation true)

theorem abs_value_le_terminal (μ : ℝ) (w : Triangle G → ℝ) (hw : VertexBalanced G w)
    {D : ℝ} (hD : 0 ≤ D) (he : ∀ e, |wheelError G w e| ≤ D) :
    |s.value w| ≤ s.terminalCost μ * D := by
  let δ := fun p => wheelError G w (dartEdge (s.root p))
  have split : s.value w = (∑ p ∈ s.paths, (s.factor p - μ)*δ p) + μ*(∑ p ∈ s.paths, δ p) := by
    unfold value; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by dsimp [δ]; ring
  have hu : |∑ p ∈ s.paths, δ p| ≤ min (s.countDeviation false) (s.countDeviation true) * D := by
    rw [min_mul_of_nonneg _ _ hD]
    exact le_min (s.abs_unweighted_le w hw false hD he) (s.abs_unweighted_le w hw true hD he)
  rw [split]
  apply (abs_add_le _ _).trans
  rw [abs_mul, terminalCost, add_mul, mul_assoc]
  apply add_le_add _ (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun p _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (he _) (abs_nonneg _)

/-- The triangle inequality at one branching vertex of the expansion. -/
theorem expand_bound (w : Triangle G → ℝ) {D : ℝ} (K : Fin 7 → ℝ)
    (hne : ∀ e : Edge G, (copiesOver G e).Nonempty)
    (he : ∀ e, |wheelError G w e| ≤ D)
    (hbranch : ∀ i, |(s.child i true).value w| ≤ K i * D) :
    |s.value (adjust G w)| ≤
      (2 * ∑ i : Fin 7, (K i + (s.child i false).mass)) * D := by
  have sumBound (v f : Fin 7 → ℝ) (hv : ∀ i, |v i| ≤ f i * D) :
      |2 * ∑ i, layerSign i * v i| ≤ 2 * ((∑ i, f i) * D) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    simpa only [abs_mul, layerSign, abs_neg, Wheel.abs_sign, one_mul] using hv i
  rw [s.expansion w hne]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add (sumBound _ K hbranch)
      (sumBound _ _ (fun i => (s.child i false).abs_value_le_mass w he))
    _ = _ := by rw [Finset.sum_add_distrib]; ring

end WheelFamily

/-- A leaf uses source counts at the present depth. A split expands the
current discrepancy by another ordered wheel. -/
inductive LayerShape : ℕ → Type
  | terminal {k : ℕ} : LayerShape k
  | split {k : ℕ} (children : Fin 7 → LayerShape k) : LayerShape (k+1)

namespace LayerShape

/-- The first source position has two exceptional second-layer children,
while position seven is estimated after just one wheel. -/
def fanSubtree (i : Fin 7) : LayerShape 2 :=
  if i = 6 then .terminal else .split (fun j =>
    if i = 0 ∧ (j = 1 ∨ j = 6) then .split (fun _ => .terminal) else .terminal)

/-- The combinatorial cost is determined by embedding multiplicities and
the reciprocal root counts only. `μ` is the main factor per path and `m`
the main rooted wheel count. -/
def cost {k : ℕ} (tree : LayerShape k) {P : Type u} (s : WheelFamily G P) (μ m : ℝ) : ℝ :=
  match tree with
  | .terminal => s.terminalCost μ
  | .split children => 2 * ∑ i : Fin 7,
      ((children i).cost (s.child i true) (μ/m) m + (s.child i false).mass)

theorem cost_bound {k : ℕ} (tree : LayerShape k) {P : Type u} (s : WheelFamily G P)
    (μ m : ℝ) (w : Triangle G → ℝ) (hw : VertexBalanced G w) {D : ℝ} (hD : 0 ≤ D)
    (hne : ∀ e : Edge G, (copiesOver G e).Nonempty)
    (he : ∀ j ≤ k, ∀ e, |wheelError G ((adjust G)^[j] w) e| ≤ D) :
    |s.value ((adjust G)^[k] w)| ≤ tree.cost s μ m * D := by
  have hbal (j : ℕ) : VertexBalanced G ((adjust G)^[j] w) := by
    induction j with
    | zero => exact hw
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact vertexBalanced_adjust G _ ih
  induction tree generalizing P μ with
  | @terminal j => exact s.abs_value_le_terminal μ _ (hbal j) hD (he j le_rfl)
  | @split j subs ih =>
    rw [Function.iterate_succ_apply', cost]
    apply s.expand_bound _ _ hne (he j (by omega))
    intro i
    exact ih i _ _ (fun t ht => he t (by omega))

end LayerShape

/-- The initial paths consist of the `uz` with `z` a common neighbor of
`u,v`. They reserve `v` for the added vertex of the glued graph. -/
def initialFan (a : G.Dart) : WheelFamily G (G.commonNeighbors a.fst a.snd) where
  paths := Finset.univ
  root := fanRoot a
  used := fun z => {a.fst,a.snd,z.val}
  factor := fun _ => 1

theorem initialFan_value (a : G.Dart) (w : Triangle G → ℝ) :
    (initialFan a).value w = fanError G w a := by
  unfold WheelFamily.value fanError commonNeighborEdges initialFan
  rw [Finset.sum_map]
  simp only [one_mul]
  rfl

/-- A numerical condition purely on the actual one-, two- and three-wheel
embedding counts of an oriented edge. -/
def fanCountCost (m : ℝ) (a : G.Dart) : ℝ :=
  2 * ∑ i : Fin 7, ((LayerShape.fanSubtree i).cost ((initialFan a).child i true) (1/m) m +
    ((initialFan a).child i false).mass)

/-- The three-layer estimate for the induction, obtained by counting paths
with fixed source edges and removing intersecting extensions at each stage. -/
theorem fanError_three_le (m : ℝ) (w : Triangle G → ℝ) (hw : VertexBalanced G w)
    {D : ℝ} (hD : 0 ≤ D) (hne : ∀ e : Edge G, (copiesOver G e).Nonempty)
    (he : ∀ j : Fin 3, ∀ e, |wheelError G ((adjust G)^[j.val] w) e| ≤ D) (a : G.Dart) :
    |fanError G ((adjust G)^[3] w) a| ≤ fanCountCost m a * D := by
  rw [← initialFan_value, show (3:ℕ) = 2+1 by rfl, Function.iterate_succ_apply']
  unfold fanCountCost
  apply (initialFan a).expand_bound _ _ hne (he 2)
  intro i
  apply (LayerShape.fanSubtree i).cost_bound _ _ _ _ hw hD hne
  intro j hj
  exact he ⟨j,by omega⟩
end Pinwheel
end
end FractionalTriangleDecomposition
