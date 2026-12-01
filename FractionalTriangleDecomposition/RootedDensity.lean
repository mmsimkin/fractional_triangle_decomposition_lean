import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

/-! # Certifying the rooted density bounds in Section 5

Split four units for each edge between its endpoints outside the roots.
If every vertex receives at most eleven units, every extension induced
by a set of new vertices has at most 11/4 times as many new edges.
-/

namespace FractionalTriangleDecomposition.RootedDensity

open Finset
variable {V E : Type*} [DecidableEq V] [Fintype E]

/-- Edges induced by the extension outside the graph induced by the roots. -/
def extraEdges (ends : E → V × V) (S W : Finset V) : Finset E :=
  univ.filter fun k =>
    (ends k).1 ∈ S ∪ W ∧ (ends k).2 ∈ S ∪ W ∧ ¬ ((ends k).1 ∈ S ∧ (ends k).2 ∈ S)

/-- The split on an edge is specified by the amount assigned to its first endpoint. -/
def charge (ends : E → V × V) (q : E → ℕ) (k : E) (x : V) : ℕ :=
  (if (ends k).1 = x then q k else 0) + (if (ends k).2 = x then 4-q k else 0)

def admissible (ends : E → V × V) (S : Finset V) (q : E → ℕ) : Prop :=
  (∀ k, q k ≤ 4 ∧ ((ends k).1 ∈ S → (ends k).2 ∉ S → q k = 0) ∧
    ((ends k).2 ∈ S → (ends k).1 ∉ S → q k = 4)) ∧
  ∀ x, x ∉ S → ∑ k, charge ends q k x ≤ 11

instance [Fintype V] (ends : E → V × V) (S : Finset V) (q : E → ℕ) :
    Decidable (admissible ends S q) := by unfold admissible; infer_instance

/-- The certificate implies the required inequality for *every* subset of new vertices. -/
theorem bound_of_admissible {ends : E → V × V} {S : Finset V} {q : E → ℕ}
    (h : admissible ends S q) (W : Finset V) (hW : Disjoint W S) :
    4*(extraEdges ends S W).card ≤ 11*W.card := by
  classical
  calc
    _ = ∑ k ∈ extraEdges ends S W, 4 := by simp [Nat.mul_comm]
    _ ≤ ∑ k ∈ extraEdges ends S W, ∑ x ∈ W, charge ends q k x := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hu,hv,he⟩ := (mem_filter.mp hk).2
      obtain ⟨h₄, h₁, h₂⟩ := h.1 k
      simp only [charge, sum_add_distrib, sum_ite_eq] 
      simp only [mem_union] at hu hv
      by_cases ha : (ends k).1 ∈ W <;> by_cases hb : (ends k).2 ∈ W <;>
        simp [ha, hb] <;> grind
    _ ≤ ∑ k : E, ∑ x ∈ W, charge ends q k x := sum_le_univ_sum_of_nonneg (by simp)
    _ = ∑ x ∈ W, ∑ k : E, charge ends q k x := sum_comm
    _ ≤ ∑ _x ∈ W, 11 := sum_le_sum fun x hx => h.2 x (disjoint_left.mp hW hx)
    _ = _ := by simp [Nat.mul_comm]

end FractionalTriangleDecomposition.RootedDensity
