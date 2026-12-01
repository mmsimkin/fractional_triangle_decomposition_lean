import FractionalTriangleDecomposition.SingleGadgetDensity

/-! # Rooted wheel counts in the one-wheel estimate

Compute the exact exponents of `n` and `p` for the prefixes and their
one-vertex extensions and substitute the estimates of Claims 5.6 and 5.8.
-/

namespace FractionalTriangleDecomposition
open scoped Classical
noncomputable section

namespace Wheel

/-- The index `t` of `Qₜ` when the shorter arc is used. -/
def depth (i : Fin 8) := min i.val (6-i.val) + 1

theorem fixed_edge_count : ∀ i : Fin 8, i ≠ 7 →
    (RootedDensity.extraEdges SingleGadgetDensity.wheelEnds root (fixedLabels i)).card =
      2 * depth i := by decide +kernel

theorem fixed_vertex_count : ∀ i : Fin 8, i ≠ 7 →
    ((fixedLabels i) \ root).card = depth i := by decide +kernel

theorem completion_edge_count : ∀ i : Fin 8, i ≠ 7 →
    (RootedDensity.extraEdges SingleGadgetDensity.wheelEnds
      (insert (newEnd i) (fixedLabels i)) Finset.univ).card = 13 - 2 * depth i := by decide +kernel

theorem completion_vertex_count : ∀ i : Fin 8, i ≠ 7 →
    ((Finset.univ : Finset (Fin 9)) \ insert (newEnd i) (fixedLabels i)).card =
      6 - depth i := by decide +kernel

end Wheel

namespace Pinwheel
open Wheel
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Substitution of items (2), (5), (8) and (9) into `OneWheelCounts`. The
prefix upper bound includes both orientations of the root edge. -/
theorem oneWheelCounts_of_rooted_counts {n p η : ℝ} (hn : 0 < n) (hp : 0 < p)
    (hroot : ∀ e, |((copiesOver G e).card : ℝ) - 2*n^7*p^15| ≤ η*(2*n^7*p^15))
    (hcodeg : ∀ u v, G.Adj u v → ((commonVertices (G := G) u v).card : ℝ) ≤ 2*(n*p^2))
    (hpre : ∀ (e : Edge G) (i : Fin 8), i ≠ 7 → ((prefixes e i).card : ℝ) ≤
      4*n^(depth i)*p^(2*depth i))
    (hext : ∀ (e : Edge G) (i : Fin 8), i ≠ 7 → ∀ ρ ∈ prefixes e i, ∀ x ∈ candidates (G := G) i ρ,
      |((completions e i ρ x).card : ℝ) - n^(6-depth i)*p^(13-2*depth i)| ≤
        η*(n^(6-depth i)*p^(13-2*depth i))) :
    OneWheelCounts G (2*n^7*p^15) (n*p^2) η := by
  refine ⟨hroot,hcodeg,?_⟩
  intro e i hi
  refine ⟨_, by positivity, ?_, hext e i hi⟩
  apply (mul_le_mul_of_nonneg_right (hpre e i hi) (by positivity)).trans
  apply le_of_eq
  field_simp
  fin_cases i <;> norm_num [depth] at hi ⊢ <;> ring

end Pinwheel
end
end FractionalTriangleDecomposition
