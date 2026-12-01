import FractionalTriangleDecomposition.OneWheelEstimate
import FractionalTriangleDecomposition.WheelIteration

/-! # One-wheel counting implies the edge induction step of Claim 6.3 -/

namespace FractionalTriangleDecomposition

open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem sum_commonVertices_eq_fanError (w : Triangle G → ℝ) (a : G.Dart) :
    (∑ x ∈ Pinwheel.commonVertices (G := G) a.fst a.snd,
      Pinwheel.discrepancyAt (wheelError G w) a.fst x) = fanError G w a := by
  unfold Pinwheel.commonVertices fanError commonNeighborEdges
  rw [← Finset.sum_set_coe, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro z _
  have hz : G.Adj a.fst z.val := z.property.1
  rw [Pinwheel.discrepancyAt, dif_pos hz]
  rfl

/-- The edge part of `WheelCancellation` follows from the rooted counts alone.
The factor `133` absorbs the three coefficients in the one-wheel estimate. -/
theorem edgeCancellation_of_oneWheelCounts {m d η q C : ℝ}
    (hm : 0 < m) (hd : 0 < d) (hη : 0 ≤ η) (hηsmall : η ≤ 1/2)
    (hdq : 1/d ≤ q) (hηq : η ≤ q) (hC : 133 ≤ C)
    (hcounts : Pinwheel.OneWheelCounts G m d η) (w : Triangle G → ℝ)
    (D L : ℝ) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hδ : ∀ e, |wheelError G w e| ≤ D) (hfan : ∀ a, |fanError G w a| ≤ L)
    (e : Edge G) : |wheelError G (Pinwheel.adjust G w) e| ≤ C * (L/d + q*D) := by
  have hlocal : ∀ u v, G.Adj u v → |∑ x ∈ Pinwheel.commonVertices (G := G) u v,
      Pinwheel.discrepancyAt (wheelError G w) u x| ≤ L := by
    intro u v huv
    let a : G.Dart := ⟨(u,v), huv⟩
    exact (sum_commonVertices_eq_fanError w a) ▸ hfan a
  apply (Pinwheel.oneWheel_discrepancy_le hm hd hη hηsmall hD hL hcounts w hδ hlocal e).trans
  have hdiv : D/d ≤ q*D := by simpa [div_eq_mul_inv, mul_comm] using
    mul_le_mul_of_nonneg_right hdq hD
  have hq : 0 ≤ q := hη.trans hηq
  calc
    14*L/d + 84*D/d + 49*η*D ≤ 133 * (L/d + q*D) := by
      rw [mul_div_assoc, mul_div_assoc]
      nlinarith [mul_le_mul_of_nonneg_right hηq hD, div_nonneg hL hd.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (by positivity)

end
end FractionalTriangleDecomposition
