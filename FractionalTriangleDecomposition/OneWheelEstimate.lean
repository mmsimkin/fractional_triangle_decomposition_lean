import FractionalTriangleDecomposition.WheelTransfer
import FractionalTriangleDecomposition.Iteration

/-! # The one-wheel cancellation in Claim 6.3(2)

Fixing a receiving edge and a source position leaves a wheel prefix, a choice
of a new common neighbor, and a rooted extension. This implements the
decomposition following (6.11). The two orientations are counted together.
-/

namespace FractionalTriangleDecomposition
open Finset
open scoped BigOperators

namespace Wheel

/-- Read the shorter arc from the receiving edge to the source. In forward
order these prefix sets are exactly the sets `Qⱼ` of Definition 5.7. -/
def fixedLabels (i : Fin 8) : Finset (Fin 9) :=
  Finset.univ.filter fun x => x = 8 ∨ x = 7 ∨ x = 0 ∨
    (if i.val ≤ 3 then x.val ≤ i.val else i.val + 1 ≤ x.val)

def oldEnd (i : Fin 8) : Fin 9 := if i.val ≤ 3 then i.castSucc else (i+1).castSucc

def newEnd (i : Fin 8) : Fin 9 := if i.val ≤ 3 then (i+1).castSucc else i.castSucc

theorem center_fixed : ∀ i : Fin 8, (8 : Fin 9) ∈ fixedLabels i := by decide
theorem old_fixed : ∀ i : Fin 8, oldEnd i ∈ fixedLabels i := by decide
theorem new_fresh : ∀ i : Fin 8, i ≠ 7 → newEnd i ∉ fixedLabels i := by decide
theorem old_ne_center : ∀ i : Fin 8, oldEnd i ≠ 8 := by decide
theorem new_ne_center : ∀ i : Fin 8, newEnd i ≠ 8 := by decide
theorem old_ne_new : ∀ i : Fin 8, oldEnd i ≠ newEnd i := by decide
theorem old_mem_face : ∀ i : Fin 8, oldEnd i ∈ face i := by decide
theorem new_mem_face : ∀ i : Fin 8, newEnd i ∈ face i := by decide
theorem rim_eq : ∀ i : Fin 8, rim i = {oldEnd i, newEnd i} := by decide
theorem fixed_card_le : ∀ i : Fin 8, (fixedLabels i).card ≤ 6 := by decide

end Wheel

open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
namespace Pinwheel

abbrev PartialWheel (V : Type*) (i : Fin 8) := ↥(Wheel.fixedLabels i) → V

def restrictLabels (i : Fin 8) (ψ : Pinwheel G) : PartialWheel V i := fun j => ψ.val j.val

def baseVertex {i : Fin 8} (ρ : PartialWheel V i) : V := ρ ⟨Wheel.oldEnd i, Wheel.old_fixed i⟩

def centerVertex {i : Fin 8} (ρ : PartialWheel V i) : V := ρ ⟨8, Wheel.center_fixed i⟩

def prefixes (e : Edge G) (i : Fin 8) : Finset (PartialWheel V i) :=
  (copiesOver G e).image (restrictLabels i)

def extensions (e : Edge G) (i : Fin 8) (ρ : PartialWheel V i) : Finset (Pinwheel G) :=
  (copiesOver G e).filter fun ψ => restrictLabels i ψ = ρ

def completions (e : Edge G) (i : Fin 8) (ρ : PartialWheel V i) (x : V) :
    Finset (Pinwheel G) := (extensions e i ρ).filter fun ψ => ψ.val (Wheel.newEnd i) = x

def commonVertices (u v : V) := (G.commonNeighbors u v).toFinset

def candidates (i : Fin 8) (ρ : PartialWheel V i) : Finset V :=
  commonVertices (G := G) (baseVertex ρ) (centerVertex ρ) \ Finset.univ.image ρ

def discrepancyAt (δ : Edge G → ℝ) (u v : V) : ℝ :=
  if h : G.Adj u v then δ ⟨s(u,v), h⟩ else 0

omit [Fintype V] in
theorem mem_face_adj (ψ : Pinwheel G) (i : Fin 8) {x y : Fin 9}
    (hx : x ∈ Wheel.face i) (hy : y ∈ Wheel.face i) (hne : x ≠ y) : G.Adj (ψ.val x) (ψ.val y) :=
  (ψ.property i).isClique (Finset.mem_map_of_mem _ hx) (Finset.mem_map_of_mem _ hy)
    (ψ.val.injective.ne hne)

omit [Fintype V] in
theorem restrict_adj (ψ : Pinwheel G) (i : Fin 8) :
    G.Adj (baseVertex (restrictLabels i ψ)) (centerVertex (restrictLabels i ψ)) :=
  mem_face_adj ψ i (Wheel.old_mem_face _) (by simp [Wheel.face]) (Wheel.old_ne_center _)

theorem candidate_of_extension (e : Edge G) {i : Fin 8} (hi : i ≠ 7)
    (ρ : PartialWheel V i) (ψ : Pinwheel G) (hψ : ψ ∈ extensions e i ρ) :
    ψ.val (Wheel.newEnd i) ∈ candidates (G := G) i ρ := by
  obtain ⟨_, rfl⟩ := Finset.mem_filter.mp hψ
  apply Finset.mem_sdiff.mpr
  constructor
  · apply Set.mem_toFinset.mpr
    exact ⟨mem_face_adj ψ i (Wheel.old_mem_face i) (Wheel.new_mem_face i) (Wheel.old_ne_new i),
      mem_face_adj ψ i (by simp [Wheel.face]) (Wheel.new_mem_face i) (Wheel.new_ne_center i).symm⟩
  · intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    exact Wheel.new_fresh i hi ((ψ.val.injective hj) ▸ j.property)

omit [Fintype V] in
theorem source_discrepancy (δ : Edge G → ℝ) (ψ : Pinwheel G) (i : Fin 8) :
    δ (ψ.rimEdge i) = discrepancyAt δ (baseVertex (restrictLabels i ψ))
      (ψ.val (Wheel.newEnd i)) := by
  have hadj := mem_face_adj ψ i (Wheel.old_mem_face _) (Wheel.new_mem_face _) (Wheel.old_ne_new _)
  change _ = discrepancyAt δ (ψ.val (Wheel.oldEnd i)) _
  rw [discrepancyAt, dif_pos hadj]
  apply congrArg δ
  apply edge_ext
  rw [rimEdge_vertices, Wheel.rim_eq, Sym2.toFinset_mk_eq]
  simp

/-- Split the signed sum of source discrepancies first by a prefix and then
by the image of the new vertex. Multiplicity is precisely the rooted count
of completions of this extended prefix. -/
theorem sum_source_by_prefix (δ : Edge G → ℝ) (e : Edge G) (i : Fin 8) (hi : i ≠ 7) :
    (∑ ψ ∈ copiesOver G e, δ (ψ.rimEdge i)) =
      ∑ ρ ∈ prefixes e i, ∑ x ∈ candidates (G := G) i ρ,
        ((completions e i ρ x).card : ℝ) * discrepancyAt δ (baseVertex ρ) x := by
  have hpre (ψ : Pinwheel G) (hψ : ψ ∈ copiesOver G e) : restrictLabels i ψ ∈ prefixes e i :=
    Finset.mem_image_of_mem _ hψ
  rw [← Finset.sum_fiberwise_of_maps_to hpre]
  apply Finset.sum_congr rfl
  intro ρ _
  change (∑ ψ ∈ extensions e i ρ, δ (ψ.rimEdge i)) = _
  rw [← Finset.sum_fiberwise_of_maps_to (candidate_of_extension e hi ρ)]
  apply Finset.sum_congr rfl
  intro x hx
  change (∑ ψ ∈ completions e i ρ x, δ (ψ.rimEdge i)) = _
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro ψ hψ
  obtain ⟨hρ, hx⟩ := Finset.mem_filter.mp hψ
  obtain ⟨_, hρ⟩ := Finset.mem_filter.mp hρ
  simp [source_discrepancy, hρ, hx]

/-- The one-wheel count inputs from items (2), (5), (8), and (9). The last
product bound combines the number of prefixes (both root orientations) with
the expected number of completions of each extended prefix. Here `m` is
`2n^7 p^15` and `d` is `np²`. -/
structure OneWheelCounts (G : SimpleGraph V) (m d η : ℝ) : Prop where
  roots (e : Edge G) : |((copiesOver G e).card : ℝ) - m| ≤ η * m
  codegree (u v : V) (h : G.Adj u v) : ((commonVertices (G := G) u v).card : ℝ) ≤ 2*d
  partialCounts (e : Edge G) (i : Fin 8) (hi : i ≠ 7) :
    ∃ C : ℝ, 0 ≤ C ∧ ((prefixes e i).card : ℝ) * C ≤ 2*m/d ∧
      ∀ ρ ∈ prefixes e i, ∀ x ∈ candidates (G := G) i ρ,
        |((completions e i ρ x).card : ℝ) - C| ≤ η * C

omit [Fintype V] in
private theorem abs_discrepancyAt {δ : Edge G → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hδ : ∀ e, |δ e| ≤ D) (u v : V) : |discrepancyAt δ u v| ≤ D := by
  unfold discrepancyAt
  split
  · exact hδ _
  · simpa using hD

/-- Removing the vertices of a prefix from a common-neighbor sum costs at
most six times the uniform edge-discrepancy bound. -/
theorem abs_candidate_sum {δ : Edge G → ℝ} {D F : ℝ} (hD : 0 ≤ D)
    (hδ : ∀ e, |δ e| ≤ D) (hfan : ∀ u v : V, G.Adj u v →
      |∑ x ∈ commonVertices (G := G) u v, discrepancyAt δ u x| ≤ F)
    (e : Edge G) (i : Fin 8) (ρ : PartialWheel V i) (hρ : ρ ∈ prefixes e i) :
    |∑ x ∈ candidates (G := G) i ρ, discrepancyAt δ (baseVertex ρ) x| ≤ F + 6 * D := by
  obtain ⟨ψ, _, hψ⟩ := Finset.mem_image.mp hρ
  have ha : G.Adj (baseVertex ρ) (centerVertex ρ) := hψ ▸ restrict_adj ψ i
  let s := commonVertices (G := G) (baseVertex ρ) (centerVertex ρ)
  let used := Finset.univ.image ρ
  have hremove : candidates (G := G) i ρ = s \ (s ∩ used) := by
    ext x
    simp [candidates, s, used]
  have hcard : (s ∩ used).card ≤ 6 := calc
    _ ≤ used.card := Finset.card_le_card Finset.inter_subset_right
    _ ≤ (Finset.univ : Finset ↥(Wheel.fixedLabels i)).card := Finset.card_image_le
    _ ≤ 6 := by simpa using Wheel.fixed_card_le i
  rw [hremove, Finset.sum_sdiff_eq_sub Finset.inter_subset_left]
  apply (abs_sub _ _).trans
  apply add_le_add (hfan _ _ ha)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _x ∈ s ∩ used, D := Finset.sum_le_sum fun x _ => abs_discrepancyAt hD hδ _ x
    _ = ((s ∩ used).card : ℝ) * D := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hD

/-- The unnormalized bound on `δ(e,i)` following equation (6.11). -/
theorem abs_sum_source_le {m d η D F : ℝ} (hd : 0 < d) (hη : 0 ≤ η) (hD : 0 ≤ D)
    (hF : 0 ≤ F) (hcounts : OneWheelCounts G m d η) (δ : Edge G → ℝ)
    (hδ : ∀ e, |δ e| ≤ D) (hfan : ∀ u v, G.Adj u v →
      |∑ x ∈ commonVertices (G := G) u v, discrepancyAt δ u x| ≤ F)
    (e : Edge G) (i : Fin 8) (hi : i ≠ 7) :
    |∑ ψ ∈ copiesOver G e, δ (ψ.rimEdge i)| ≤
      (2*m/d) * (F + 6*D + 2*d*η*D) := by
  obtain ⟨C, hC, hprod, hclose⟩ := hcounts.partialCounts e i hi
  rw [sum_source_by_prefix δ e i hi]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ρ ∈ prefixes e i, C * (F + 6*D + 2*d*η*D) := by
      apply Finset.sum_le_sum
      intro ρ hρ
      obtain ⟨ψ, _, hmap⟩ := Finset.mem_image.mp hρ
      have ha : G.Adj (baseVertex ρ) (centerVertex ρ) := hmap ▸ restrict_adj ψ i
      have hsub : candidates (G := G) i ρ ⊆ commonVertices (G := G)
          (baseVertex ρ) (centerVertex ρ) := Finset.sdiff_subset
      have hnum : ((candidates (G := G) i ρ).card : ℝ) ≤ 2*d :=
        (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hcounts.codegree _ _ ha)
      apply (weighted_sum_le _ _ _ (hclose ρ hρ)
        (fun x _ => abs_discrepancyAt hD hδ (baseVertex ρ) x)).trans
      rw [abs_of_nonneg hC]
      calc
        _ ≤ C * (F + 6*D) + (2*d) * ((η*C) * D) :=
          add_le_add (mul_le_mul_of_nonneg_left (abs_candidate_sum hD hδ hfan e i ρ hρ) hC)
            (mul_le_mul_of_nonneg_right hnum (by positivity))
        _ = _ := by ring
    _ = (((prefixes e i).card : ℝ) * C) * (F + 6*D + 2*d*η*D) := by simp [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hprod (by positivity)

/-- Claim 6.3(2)'s induction step before absorbing constants into a power of
`n`. It uses the previous common-neighbor discrepancy bound `F` and the
previous uniform edge discrepancy bound `D`. -/
theorem oneWheel_discrepancy_le {m d η D F : ℝ} (hm : 0 < m) (hd : 0 < d)
    (hη : 0 ≤ η) (hηsmall : η ≤ 1 / 2) (hD : 0 ≤ D) (hF : 0 ≤ F)
    (hcounts : OneWheelCounts G m d η) (w : Triangle G → ℝ)
    (hδ : ∀ e, |EdgeAdjustment.discrepancy (incidentTriangles G) w e| ≤ D)
    (hfan : ∀ u v, G.Adj u v → |∑ x ∈ commonVertices (G := G) u v,
      discrepancyAt (EdgeAdjustment.discrepancy (incidentTriangles G) w) u x| ≤ F)
    (e : Edge G) :
    |EdgeAdjustment.discrepancy (incidentTriangles G) (adjust G w) e| ≤
      14*F/d + 84*D/d + 49*η*D := by
  let δ := EdgeAdjustment.discrepancy (incidentTriangles G) w
  let main := ∑ i ∈ Finset.univ.erase (7 : Fin 8), (Wheel.sign i : ℝ) *
    (m⁻¹ * ∑ ψ ∈ copiesOver G e, δ (ψ.rimEdge i))
  let S := F + 6*D + 2*d*η*D
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hcounts.roots e)
  have hsize : ((copiesOver G e).card : ℝ) ≤ 3*m/2 := by nlinarith [mul_le_mul_of_nonneg_right hηsmall hm.le]
  have hpos : 0 < ((copiesOver G e).card : ℝ) := by nlinarith [mul_le_mul_of_nonneg_right hηsmall hm.le]
  have hne := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  have happ : |EdgeAdjustment.discrepancy (incidentTriangles G) (adjust G w) e + main| ≤
      7 * ((copiesOver G e).card : ℝ) * (D * (2*η/m)) :=
    discrepancy_adjust_approx w e hne hδ fun f => reciprocal_count_error hm hηsmall (hcounts.roots f)
  have hmain : |main| ≤ 7 * (m⁻¹ * ((2*m/d)*S)) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have hterm (i : Fin 8) (hi : i ∈ Finset.univ.erase (7 : Fin 8)) :
        |(Wheel.sign i : ℝ) * (m⁻¹ * ∑ ψ ∈ copiesOver G e, δ (ψ.rimEdge i))| ≤
          m⁻¹ * ((2*m/d)*S) := by
      rw [abs_mul, Wheel.abs_sign, one_mul, abs_mul, abs_of_pos (inv_pos.mpr hm)]
      exact mul_le_mul_of_nonneg_left
        (abs_sum_source_le hd hη hD hF hcounts δ hδ hfan e i (Finset.ne_of_mem_erase hi))
        (inv_nonneg.mpr hm.le)
    simpa [show (Finset.univ.erase (7 : Fin 8)).card = 7 by decide] using
      Finset.sum_le_sum (g := fun _ => m⁻¹ * ((2*m/d)*S)) hterm
  calc
    _ ≤ |EdgeAdjustment.discrepancy (incidentTriangles G) (adjust G w) e + main| + |main| := by
      simpa using abs_sub (EdgeAdjustment.discrepancy (incidentTriangles G) (adjust G w) e + main) main
    _ ≤ 7 * (3*m/2) * (D * (2*η/m)) + 7 * (m⁻¹ * ((2*m/d)*S)) :=
      add_le_add (happ.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsize (by norm_num)) (by positivity))) hmain
    _ = _ := by dsimp [S]; field_simp; ring

end Pinwheel
end
end FractionalTriangleDecomposition
