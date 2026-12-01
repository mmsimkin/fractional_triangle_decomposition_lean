import Mathlib

/-! # The edge adjustment operator

Equations (6.6)–(6.9) and the calculation preceding (6.10) of
Mahabaduge–Simkin, *On fractional triangle decompositions of random graphs*.
The sums below also apply to the edge and vertex incidence sets of a graph.
The concrete octagonal pinwheels are constructed in `Pinwheel.lean`.
-/

namespace FractionalTriangleDecomposition

open Finset

namespace EdgeAdjustment

noncomputable section

variable {E T : Type*} [Fintype E]

/-- Equation (6.6), with `support e` the triangles containing `e`. -/
def discrepancy (support : E → Finset T) (w : T → ℝ) (e : E) : ℝ :=
  (∑ t ∈ support e, w t) - 1

/-- Subtract the weighted average gadgets, as in equation (6.8). -/
def adjust (support : E → Finset T) (Φ : E → T → ℝ) (w : T → ℝ) (t : T) : ℝ :=
  w t - ∑ e, discrepancy support w e * Φ e t

/-- Total change on any prescribed set of triangles. This applies to both edge
and vertex totals. -/
theorem sum_adjust (support : E → Finset T) (Φ : E → T → ℝ) (w : T → ℝ) (S : Finset T) :
    ∑ t ∈ S, adjust support Φ w t =
      (∑ t ∈ S, w t) - ∑ e, discrepancy support w e * ∑ t ∈ S, Φ e t := by
  classical
  simp only [adjust, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := S)]

/-- A zero vertex total for each gadget implies the adjustment preserves
the vertex weight. -/
theorem sum_adjust_of_zero (support : E → Finset T) (Φ : E → T → ℝ) (w : T → ℝ)
    (S : Finset T) (h : ∀ e, ∑ t ∈ S, Φ e t = 0) :
    ∑ t ∈ S, adjust support Φ w t = ∑ t ∈ S, w t := by
  simp [sum_adjust, h]

/-- Each source edge cancels its own discrepancy. The remaining discrepancy
at the receiving edge is the negative sum of the off-diagonal contributions. -/
theorem discrepancy_adjust [DecidableEq E] (support : E → Finset T) (Φ : E → T → ℝ)
    (w : T → ℝ) (e : E) (hdiag : ∑ t ∈ support e, Φ e t = 1) :
    discrepancy support (adjust support Φ w) e =
      -∑ f ∈ Finset.univ.erase e, discrepancy support w f * ∑ t ∈ support e, Φ f t := by
  classical
  unfold discrepancy
  rw [sum_adjust, ← Finset.add_sum_erase _ _ (Finset.mem_univ e), hdiag, mul_one]
  unfold discrepancy
  ring

/-- The first bound in Claim 6.3, expressed using the total absolute average
gadget weight at a triangle. -/
theorem abs_adjust_sub_le (support : E → Finset T) (Φ : E → T → ℝ)
    (w : T → ℝ) (t : T) {D : ℝ} (hδ : ∀ e, |discrepancy support w e| ≤ D) :
    |adjust support Φ w t - w t| ≤ D * ∑ e, |Φ e t| := by
  classical
  simp only [adjust, sub_sub_cancel_left, abs_neg]
  calc
    _ ≤ ∑ e, |discrepancy support w e * Φ e t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      simp only [abs_mul, Finset.mul_sum]
      exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hδ e) (abs_nonneg _)

omit [Fintype E] in
/-- Equation (6.7). Members of `copies e` have root edge `e`. -/
def average {P : Type*} (copies : E → Finset P) (weight : P → T → ℝ) (e : E) (t : T) : ℝ :=
  (∑ ψ ∈ copies e, weight ψ t) / (copies e).card

omit [Fintype E] in
theorem sum_average {P : Type*} (copies : E → Finset P) (weight : P → T → ℝ)
    (e : E) (S : Finset T) :
    ∑ t ∈ S, average copies weight e t =
      (∑ ψ ∈ copies e, ∑ t ∈ S, weight ψ t) / (copies e).card := by
  classical
  simp only [average, Finset.sum_div]
  rw [Finset.sum_comm (s := S)]

omit [Fintype E] in
theorem average_constant_total {P : Type*} (copies : E → Finset P) (weight : P → T → ℝ)
    (e : E) (S : Finset T) {c : ℝ} (hne : (copies e).Nonempty)
    (h : ∀ ψ ∈ copies e, ∑ t ∈ S, weight ψ t = c) :
    ∑ t ∈ S, average copies weight e t = c := by
  rw [sum_average, Finset.sum_congr rfl h]
  have hpos : 0 < ((copies e).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  simp [hpos.ne', nsmul_eq_mul]

/-- Counting form of Claim 6.3(1): each nonzero coefficient has magnitude at
most one, each edge has at least `B` copies, and the total number of supported
copies at the triangle is at most `K`. -/
theorem sum_abs_average_le {P : Type*} (copies : E → Finset P) (weight : P → T → ℝ)
    (t : T) (B K : ℝ) (hB : 0 < B)
    (hlower : ∀ e, B ≤ ((copies e).card : ℝ))
    (hunit : ∀ e, ∀ ψ ∈ copies e, |weight ψ t| ≤ 1)
    (hcount : ∑ e, (∑ ψ ∈ copies e, if weight ψ t = 0 then (0 : ℝ) else 1) ≤ K) :
    ∑ e, |average copies weight e t| ≤ K / B := by
  classical
  calc
    _ ≤ ∑ e, (∑ ψ ∈ copies e, if weight ψ t = 0 then (0 : ℝ) else 1) / B := by
      apply Finset.sum_le_sum
      intro e _
      have hpos : 0 < ((copies e).card : ℝ) := lt_of_lt_of_le hB (hlower e)
      rw [average, abs_div, abs_of_pos hpos]
      apply div_le_div₀ _ _ hB (hlower e)
      · positivity
      · calc
          _ ≤ ∑ ψ ∈ copies e, |weight ψ t| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ _ := Finset.sum_le_sum fun ψ hψ => by
            by_cases h : weight ψ t = 0
            · simp [h]
            · simpa [h] using hunit e ψ hψ
    _ ≤ _ := by rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hcount hB.le

end

end EdgeAdjustment
end FractionalTriangleDecomposition
