import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-! # Triangle weights (Sections 2.1 and 6.1) -/

namespace FractionalTriangleDecomposition

open scoped BigOperators Classical
noncomputable section

variable {V : Type*} (G : SimpleGraph V)

abbrev Triangle := {s : Finset V // G.IsNClique 3 s}
abbrev Edge := ↥G.edgeSet

variable [Fintype V]

/-- The triangles containing the unordered edge `e`. -/
def incidentTriangles (e : Edge G) : Finset (Triangle G) :=
  Finset.univ.filter fun t => e.val.toFinset ⊆ t.val

@[simp]
theorem mem_incidentTriangles (e : Edge G) (t : Triangle G) :
    t ∈ incidentTriangles G e ↔ e.val.toFinset ⊆ t.val := by
  simp [incidentTriangles]

def IsFractionalTriangleDecomposition (w : Triangle G → ℝ) : Prop :=
  (∀ t, 0 ≤ w t) ∧ ∀ e : Edge G, ∑ t ∈ incidentTriangles G e, w t = 1

def HasFractionalTriangleDecomposition : Prop :=
  ∃ w, IsFractionalTriangleDecomposition G w

/-- Summing a weighting at a vertex is a linear functional. -/
def vertexWeight (x : V) : (Triangle G → ℝ) →ₗ[ℝ] ℝ where
  toFun w := ∑ t : Triangle G, if x ∈ t.val then w t else 0
  map_add' a b := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    split <;> simp_all
  map_smul' c w := by
    simp only [RingHom.id_apply, Finset.smul_sum, Pi.smul_apply]
    apply Finset.sum_congr rfl
    intro t _
    split <;> simp_all

theorem sum_vertexWeight (w : Triangle G → ℝ) :
    ∑ x, vertexWeight G x w = 3 * ∑ t, w t := by
  change (∑ x : V, ∑ t : Triangle G, if x ∈ t.val then w t else 0) = _
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.sum_filter]
  simp [t.property.card_eq]

/-- Section 6.1, the constant weighting with total mass `|E| / 3`. -/
def uniformWeight : Triangle G → ℝ :=
  fun _ => (Fintype.card (Edge G) : ℝ) / (3 * Fintype.card (Triangle G))

theorem sum_uniformWeight (hne : Nonempty (Triangle G)) :
    ∑ t, uniformWeight G t = (Fintype.card (Edge G) : ℝ) / 3 := by
  simp [uniformWeight, field]

def vertexDefect (w : Triangle G → ℝ) (x : V) : ℝ :=
  vertexWeight G x w - G.degree x / 2

def VertexBalanced (w : Triangle G → ℝ) : Prop :=
  ∀ x, vertexWeight G x w = G.degree x / 2

/-- Equation (6.2), by the handshaking lemma and triple counting triangles. -/
theorem sum_vertexDefect_uniform (hne : Nonempty (Triangle G)) :
    ∑ x, vertexDefect G (uniformWeight G) x = 0 := by
  simp only [vertexDefect, Finset.sum_sub_distrib, ← Finset.sum_div,
    sum_vertexWeight, sum_uniformWeight G hne, ← Nat.cast_sum]
  rw [G.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card]
  push_cast
  ring

end
end FractionalTriangleDecomposition
