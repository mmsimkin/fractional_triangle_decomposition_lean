import FractionalTriangleDecomposition.MomentCounting

/-! # A fixed even moment bound for counts of Bernoulli monomials

This supplies the polynomial decay required for the union bound in Corollary 4.3.
The constants may depend on the moment order and on the size of the pattern.
-/

namespace FractionalTriangleDecomposition.PolynomialMoments

open MeasureTheory Finset
open scoped Classical
noncomputable section
variable {Ω J L : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Set J) (p : ℝ) [Fintype L]
variable (F : L → Finset J) (allowed : Finset J)
    (hmean : ∀ A ⊆ allowed, ∫ ω, indicator X A ω ∂μ = p^A.card)
    (hF : ∀ v, F v ⊆ allowed)

omit [Fintype L] in
include hmean hF in
theorem word_bound (hp : 0 ≤ p) (hp' : p ≤ 1) {R : ℝ} (hR : 1 ≤ R) (l : ℕ)
    (x : Fin (2*l) → L) :
    |moment μ X p ∅ univ (F ∘ x)| * R^l ≤ 2^(2*l) *
      (tiltedMass F p R x + tiltedMass F p R (x ∘ Fin.rev)) := by
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hm (y : Fin (2*l) → L) : 0 ≤ tiltedMass F p R y := by unfold tiltedMass; positivity
  by_cases hn : ∀ i, ∃ j, j ≠ i ∧ ¬Disjoint (F (x i)) (F (x j))
  · have hc := hits_or_reverse F x hn
    have hb := moment_abs_le allowed hmean hp hp' ∅ univ (F ∘ x)
      (empty_subset _) (fun i _ => hF (x i))
    simp only [card_univ, Fintype.card_fin, empty_union] at hb
    change _ ≤ 2^(2*l) * p^(used F x).card at hb
    apply (mul_le_mul_of_nonneg_right hb (pow_nonneg hR₀ l)).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases (show l ≤ hits F x ∨ l ≤ hits F (x ∘ Fin.rev) by omega) with h | h
    · apply le_add_of_le_of_nonneg _ (hm _)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR h) (pow_nonneg hp _)
    · apply le_add_of_nonneg_of_le (hm _) _
      unfold tiltedMass
      rw [used_reverse]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR h) (pow_nonneg hp _)
  · push Not at hn
    obtain ⟨i, hi⟩ := hn
    rw [moment_zero_of_isolated allowed hmean univ (F ∘ x) (fun j _ => hF (x j))
      i (mem_univ _) (fun j _ hj => hi j hj), abs_zero, zero_mul]
    exact mul_nonneg (by positivity) (add_nonneg (hm _) (hm _))

include hmean hF in
theorem even_moment_le (hp : 0 ≤ p) (hp' : p ≤ 1) {R M D : ℝ} (hR : 1 ≤ R)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (h₀ : ∑ v, p^(F v).card ≤ M)
    (hderiv : ∀ B : Finset J, B.Nonempty →
      (∑ v, if B ⊆ F v then p^((F v \ B).card) else 0) ≤ D)
    (k : ℕ) (hk : ∀ v, (F v).card ≤ k) (l : ℕ) :
    (∫ ω, |∑ v, centered X p (F v) ω|^(2*l) ∂μ)*R^l ≤
      (2*2^(2*l))*(M+2^((2*l)*k)*(R*D))^(2*l) := by
  let e : (Fin (2*l) → L) ≃ (Fin (2*l) → L) :=
    ⟨fun x => x ∘ Fin.rev, fun x => x ∘ Fin.rev, fun _ => by ext; simp, fun _ => by ext; simp⟩
  have hr : (∑ x : Fin (2*l) → L, tiltedMass F p R (x ∘ Fin.rev)) = ∑ x, tiltedMass F p R x :=
    e.sum_comp _
  have hi : (∫ ω, |∑ v, centered X p (F v) ω|^(2*l) ∂μ) =
      ∑ x : Fin (2*l) → L, moment μ X p ∅ univ (F ∘ x) := by
    simp only [pow_abs_two_mul, Fintype.sum_pow, integral_finsetSum _ (fun _ _ => Integrable.of_finite),
      moment, indicator, coe_empty, Set.empty_subset, if_true, one_mul, Function.comp_apply]
  rw [hi, sum_mul]
  calc
    _ ≤ ∑ x : Fin (2*l) → L, 2^(2*l)*(tiltedMass F p R x + tiltedMass F p R (x ∘ Fin.rev)) := by
      apply sum_le_sum
      intro x _
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (zero_le_one.trans hR) _)).trans
        (word_bound μ X p F allowed hmean hF hp hp' hR l x)
    _ = (2*2^(2*l))*(∑ x : Fin (2*l) → L, tiltedMass F p R x) := by
      rw [← mul_sum, sum_add_distrib, hr]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_tiltedMass_le F hp (zero_le_one.trans hR)
      hM hD h₀ hderiv k (2*l) hk (2*l) le_rfl) (by positivity)

include hmean hF in
/-- Markov's inequality for the even moment, with the mean scale left factored. -/
theorem tail_mul_le (hp : 0 ≤ p) (hp' : p ≤ 1) {R M D t : ℝ} (hR : 1 ≤ R)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (ht : 0 ≤ t) (h₀ : ∑ v, p^(F v).card ≤ M)
    (hderiv : ∀ B : Finset J, B.Nonempty →
      (∑ v, if B ⊆ F v then p^((F v \ B).card) else 0) ≤ D)
    (k : ℕ) (hk : ∀ v, (F v).card ≤ k) (l : ℕ) :
    ((t^(2*l)*R^l)*μ.real {ω | t < |∑ v, centered X p (F v) ω|}) ≤
      (2*2^(2*l))*(M+2^((2*l)*k)*(R*D))^(2*l) := by
  have h := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (f := fun ω => |∑ v, centered X p (F v) ω|^(2*l))
    (Filter.Eventually.of_forall fun _ => pow_nonneg (abs_nonneg _) _) Integrable.of_finite (t^(2*l))
  have he : μ.real {ω | t < |∑ v, centered X p (F v) ω|} ≤
      μ.real {ω | t^(2*l) ≤ |∑ v, centered X p (F v) ω|^(2*l)} :=
    measureReal_mono fun ω (hh : t < _) => pow_le_pow_left₀ ht hh.le _
  rw [mul_right_comm, mul_assoc, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left he (pow_nonneg ht _)).trans h)
    (pow_nonneg (zero_le_one.trans hR) _)).trans
    (even_moment_le μ X p F allowed hmean hF hp hp' hR hM hD h₀ hderiv k hk l)

end
end FractionalTriangleDecomposition.PolynomialMoments
