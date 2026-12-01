import FractionalTriangleDecomposition.Basic
import FractionalTriangleDecomposition.EdgeAdjustment

/-! # Octagonal pinwheels

The eight faces and their alternating signs are Definition 5.5. A copy is
labelled, so both orientations at its root count in the average (6.7).
-/

namespace FractionalTriangleDecomposition

open scoped BigOperators
open Finset

namespace Wheel

/-- The rim is labelled 0,…,7 and the centre is 8. -/
def face (i : Fin 8) : Finset (Fin 9) :=
  {8, i.castSucc, (i + 1).castSucc}

/-- The sign `(-1)^(i+1)` of a face, as an integer to allow exact evaluation. -/
def sign (i : Fin 8) : ℤ := if i.val % 2 = 0 then -1 else 1

def root : Finset (Fin 9) := {0, 7}

theorem vertex_cancellation : ∀ x : Fin 9,
    (∑ i : Fin 8, if x ∈ face i then sign i else 0) = 0 := by decide

theorem root_total : (∑ i : Fin 8, if root ⊆ face i then sign i else 0) = 1 := by decide

theorem face_injective : Function.Injective face := by
  change ∀ ⦃i j : Fin 8⦄, face i = face j → i = j
  decide

theorem abs_sign (i : Fin 8) : |(sign i : ℝ)| = 1 := by
  unfold sign
  split <;> norm_num

end Wheel

open scoped Classical
noncomputable section

variable {V : Type*} (G : SimpleGraph V)

/-- An embedding of the wheel, including its root edge. Requiring the eight
faces to span triangles requires exactly the sixteen edges of the wheel. -/
def Pinwheel := {f : Fin 9 ↪ V // ∀ i, G.IsNClique 3 ((Wheel.face i).map f)}

namespace Pinwheel

variable {G}

def triangle (ψ : Pinwheel G) (i : Fin 8) : Triangle G :=
  ⟨(Wheel.face i).map ψ.val, ψ.property i⟩

def rootVertices (ψ : Pinwheel G) : Finset V := Wheel.root.map ψ.val

theorem triangle_injective (ψ : Pinwheel G) : Function.Injective ψ.triangle := by
  intro i j h
  exact Wheel.face_injective (Finset.map_injective _ (congrArg Subtype.val h))

/-- The signed triangle weighting of one copy in Definition 5.5. -/
def weight (ψ : Pinwheel G) (t : Triangle G) : ℝ :=
  ∑ i : Fin 8, if ψ.triangle i = t then (Wheel.sign i : ℝ) else 0

theorem abs_weight_le_one (ψ : Pinwheel G) (t : Triangle G) : |ψ.weight t| ≤ 1 := by
  by_cases ht : ∃ j, ψ.triangle j = t
  · obtain ⟨j, rfl⟩ := ht
    simp [weight, ψ.triangle_injective.eq_iff, Wheel.abs_sign]
  · simp [weight, not_exists.mp ht]

/-- Total on a finset of triangles, reindexed by the eight labelled faces. -/
theorem sum_weight (ψ : Pinwheel G) (S : Finset (Triangle G)) :
    (∑ t ∈ S, ψ.weight t) =
      ∑ i : Fin 8, if ψ.triangle i ∈ S then (Wheel.sign i : ℝ) else 0 := by
  unfold weight
  rw [Finset.sum_comm]
  simp

variable [Fintype V]

theorem sum_root (ψ : Pinwheel G) (e : Edge G) (he : e.val.toFinset = ψ.rootVertices) :
    ∑ t ∈ incidentTriangles G e, ψ.weight t = 1 := by
  rw [ψ.sum_weight]
  simp only [mem_incidentTriangles, triangle, he, rootVertices, Finset.map_subset_map]
  exact_mod_cast Wheel.root_total

theorem vertex_zero (ψ : Pinwheel G) (x : V) : vertexWeight G x ψ.weight = 0 := by
  change (∑ t : Triangle G, if x ∈ t.val then ψ.weight t else 0) = 0
  rw [← Finset.sum_filter, sum_weight]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, triangle]
  by_cases hx : ∃ j, ψ.val j = x
  · obtain ⟨j, rfl⟩ := hx
    simp only [Finset.mem_map']
    exact_mod_cast Wheel.vertex_cancellation j
  · have h (i : Fin 8) : x ∉ (Wheel.face i).map ψ.val := by
      intro hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hmem
      exact hx ⟨j, hj⟩
    simp [h]

instance : Fintype (Pinwheel G) :=
  inferInstanceAs (Fintype {f : Fin 9 ↪ V // ∀ i, G.IsNClique 3 ((Wheel.face i).map f)})

variable (G)

/-- All wheel copies with a fixed unoriented root edge. -/
def copiesOver (e : Edge G) : Finset (Pinwheel G) :=
  Finset.univ.filter fun ψ => ψ.rootVertices = e.val.toFinset

@[simp] theorem mem_copiesOver (e : Edge G) (ψ : Pinwheel G) :
    ψ ∈ copiesOver G e ↔ ψ.rootVertices = e.val.toFinset := by simp [copiesOver]

/-- Equation (6.7). -/
def averaged (e : Edge G) : Triangle G → ℝ :=
  EdgeAdjustment.average (copiesOver G) weight e

theorem averaged_on_root (e : Edge G) (hne : (copiesOver G e).Nonempty) :
    ∑ t ∈ incidentTriangles G e, averaged G e t = 1 := by
  apply EdgeAdjustment.average_constant_total _ _ _ _ hne
  intro ψ hψ
  exact sum_root ψ e ((mem_copiesOver G e ψ).mp hψ).symm

theorem averaged_vertex_zero (e : Edge G) (x : V) :
    vertexWeight G x (averaged G e) = 0 := by
  classical
  change (∑ t : Triangle G, if x ∈ t.val then averaged G e t else 0) = 0
  rw [← Finset.sum_filter]
  unfold averaged
  rw [EdgeAdjustment.sum_average]
  have h (ψ : Pinwheel G) :
      ∑ t ∈ (Finset.univ.filter fun t : Triangle G => x ∈ t.val), weight ψ t = 0 := by
    rw [Finset.sum_filter]
    exact vertex_zero ψ x
  simp [h]

/-- The actual stage-three operator (6.8). -/
def adjust := EdgeAdjustment.adjust (incidentTriangles G) (averaged G)

theorem vertexWeight_adjust (w : Triangle G → ℝ) (x : V) :
    vertexWeight G x (adjust G w) = vertexWeight G x w := by
  change (∑ t : Triangle G, if x ∈ t.val then adjust G w t else 0) =
    ∑ t : Triangle G, if x ∈ t.val then w t else 0
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply EdgeAdjustment.sum_adjust_of_zero
  intro e
  rw [Finset.sum_filter]
  exact averaged_vertex_zero G e x

theorem vertexBalanced_adjust (w : Triangle G → ℝ) (hw : VertexBalanced G w) :
    VertexBalanced G (adjust G w) := fun x => (vertexWeight_adjust G w x).trans (hw x)

theorem discrepancy_adjust (w : Triangle G → ℝ) (e : Edge G) (hne : (copiesOver G e).Nonempty) :
    EdgeAdjustment.discrepancy (incidentTriangles G) (adjust G w) e =
      -∑ f ∈ Finset.univ.erase e, EdgeAdjustment.discrepancy (incidentTriangles G) w f *
        ∑ t ∈ incidentTriangles G e, averaged G f t :=
  EdgeAdjustment.discrepancy_adjust _ _ _ _ (averaged_on_root G e hne)

/-- Claim 6.3(1), from the lower bound in item (5) and the support count in
item (7). The parameter `D` can be any uniform bound on the edge discrepancies. -/
theorem abs_adjust_sub_le (w : Triangle G → ℝ) (t : Triangle G)
    {n p D : ℝ} (hn : 0 < n) (hp : 0 < p) (hD : 0 ≤ D)
    (hδ : ∀ e, |EdgeAdjustment.discrepancy (incidentTriangles G) w e| ≤ D)
    (hcopies : ∀ e, n ^ 7 * p ^ 15 ≤ ((copiesOver G e).card : ℝ))
    (hsupport : ∑ e, (∑ ψ ∈ copiesOver G e, if weight ψ t = 0 then (0 : ℝ) else 1)
      ≤ 50 * n ^ 6 * p ^ 13) :
    |adjust G w t - w t| ≤ D * (50 / (n * p ^ 2)) := by
  apply (EdgeAdjustment.abs_adjust_sub_le _ _ _ _ hδ).trans
  apply mul_le_mul_of_nonneg_left _ hD
  calc
    _ ≤ (50 * n ^ 6 * p ^ 13) / (n ^ 7 * p ^ 15) :=
      EdgeAdjustment.sum_abs_average_le _ _ t _ _ (by positivity) hcopies
        (fun _ ψ _ => ψ.abs_weight_le_one t) hsupport
    _ = _ := by field_simp

end Pinwheel

end
end FractionalTriangleDecomposition
