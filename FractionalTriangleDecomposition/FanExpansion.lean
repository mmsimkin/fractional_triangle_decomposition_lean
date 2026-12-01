import FractionalTriangleDecomposition.HubFan
import FractionalTriangleDecomposition.WheelLayers

/-! # Beginning the common-neighbor expansion

Each wheel in the receiving fan remembers its common neighbor in label zero.
This identifies the first layer of the expansion with the weighted sums of
(6.12), including the special `H₆` term at its seventh source position.
-/

namespace FractionalTriangleDecomposition
namespace Pinwheel

open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem sum_fanRoot (a : G.Dart) (f : Pinwheel G → ℝ) :
    (∑ z : G.commonNeighbors a.fst a.snd, ∑ ψ ∈ orientedCopies (fanRoot a z), f ψ) =
      ∑ ψ ∈ fanCopies a, f ψ := by
  have heq (z : G.commonNeighbors a.fst a.snd) :
      orientedCopies (fanRoot a z) = (fanCopies a).filter fun ψ => ψ.val 0 = z.val := by
    ext ψ
    have hz : G.Adj a.snd z.val := z.property.2
    change (ψ ∈ Finset.univ.filter (fun ξ : Pinwheel G => ξ.val 7 = a.fst ∧ ξ.val 0 = z.val)) ↔ _
    simp only [fanCopies, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h7,h0⟩
      exact ⟨⟨h7,h0 ▸ hz⟩,h0⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  simp_rw [heq]
  rw [Finset.sum_set_coe (G.commonNeighbors a.fst a.snd) (f := fun z : V =>
    ∑ ψ ∈ (fanCopies a).filter (fun ξ => ξ.val 0 = z), f ψ)]
  apply Finset.sum_fiberwise_of_maps_to
  intro ψ hψ
  obtain ⟨h7, hv⟩ := (Finset.mem_filter.mp hψ).2
  apply Set.mem_toFinset.mpr
  rw [← h7]
  exact ⟨(ψ.rimEdge 7).property, hv⟩

/-- The unrestricted first-layer branch on source position `i`. -/
theorem branchSum_fanRoot (a : G.Dart) (δ : Edge G → ℝ) (i : Fin 7) :
    branchSum Finset.univ (fanRoot a) (fun _ => 1) (fun _ _ => True) i δ =
      ∑ ψ ∈ fanCopies a, δ (ψ.rimEdge i.castSucc) / (copiesOver G (ψ.rimEdge i.castSucc)).card := by
  rw [branchSum, sum_children]
  simp only [Finset.filter_true, childFactor, sourceDart_edge, one_div, ← div_eq_inv_mul]
  exact sum_fanRoot a _

/-- Equation (6.12) with the chosen orientation and the factor two. -/
theorem fanError_adjust (a : G.Dart) (w : Triangle G → ℝ)
    (hroot : ∀ e, (copiesOver G e).Nonempty) :
    fanError G (adjust G w) a = 2 * ∑ i : Fin 7, layerSign i *
      branchSum Finset.univ (fanRoot a) (fun _ => 1) (fun _ _ => True) i (wheelError G w) := by
  rw [fanError, commonNeighborEdges, Finset.sum_map]
  change (∑ z : G.commonNeighbors a.fst a.snd, wheelError G (adjust G w) (dartEdge (fanRoot a z))) = _
  simp_rw [discrepancy_adjust_oriented w _ (hroot _)]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum, branchSum_fanRoot]
  simp_rw [sourceDart_edge]
  rw [sum_fanRoot]

end
end Pinwheel
end FractionalTriangleDecomposition
