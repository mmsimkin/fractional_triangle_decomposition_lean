import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-! # Theorem 4.1, the multiplicative Chernoff bound

We use the finite probability spaces needed for the random graph model.
Choosing the two exponential tilts ±2δ/3 gives the constant 1/3.
-/

namespace FractionalTriangleDecomposition

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Classical
noncomputable section
variable {Ω ι : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- A zero-one random variable has moment-generating function 1 + (exp(t)-1)E[X]. -/
theorem mgf_zero_one (X : Ω → ℝ) (hX : ∀ ω, X ω = 0 ∨ X ω = 1) (t : ℝ) :
    mgf X μ t = 1 + (exp t - 1) * ∫ ω, X ω ∂μ := by
  have he : (fun ω => exp (t * X ω)) = fun ω => 1 + (exp t - 1) * X ω := by
    funext ω
    rcases hX ω with hx | hx <;> simp [hx]
  rw [mgf, he, integral_add (integrable_const _) Integrable.of_finite, integral_const_mul]
  simp

private theorem exp_quadratic {x : ℝ} (hx : |x| ≤ 1) :
    exp x ≤ 1 + x + 3/4*x^2 := by
  have h := (abs_le.mp (Real.exp_bound (n := 2) hx (by decide))).2
  norm_num [Finset.sum_range_succ, sq_abs] at h
  linarith

/-- Theorem 4.1 for finite sums of independent Bernoulli variables,
allowing a different success probability for every variable. -/
theorem multiplicative_chernoff [Fintype ι] (X : ι → Ω → ℝ)
    (hX : ∀ i ω, X i ω = 0 ∨ X i ω = 1) (hind : iIndepFun X μ)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    let Y := ∑ i, X i
    let m := ∑ i, ∫ ω, X i ω ∂μ
    μ.real {ω | δ*m ≤ |Y ω - m|} ≤ 2*exp (-(m*δ^2)/3) := by
  let Y := ∑ i, X i
  let m := ∑ i, ∫ ω, X i ω ∂μ
  change μ.real {ω | δ*m ≤ |Y ω - m|} ≤ _
  have hm : 0 ≤ m := Finset.sum_nonneg fun i _ =>
    integral_nonneg fun ω => (hX i ω).elim (fun h => h.ge) (fun h => h ▸ zero_le_one)
  have hmom (t : ℝ) : mgf Y μ t ≤ exp ((exp t-1)*m) := by
    rw [show mgf Y μ t = ∏ i, mgf (X i) μ t from hind.mgf_sum (fun _ => measurable_of_finite _) _]
    calc
      _ ≤ ∏ i, exp ((exp t-1)*∫ ω, X i ω ∂μ) := by
        apply Finset.prod_le_prod (fun _ _ => mgf_nonneg)
        intro i _
        rw [mgf_zero_one μ (X i) (hX i)]
        linarith [Real.add_one_le_exp ((exp t-1)*∫ ω, X i ω ∂μ)]
      _ = _ := by rw [← Real.exp_sum, ← Finset.mul_sum]
  let t := 2*δ/3
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htab : |t| ≤ 1 := by rw [abs_of_nonneg ht]; dsimp [t]; linarith
  have hup : μ.real {ω | (1+δ)*m ≤ Y ω} ≤ exp (-(m*δ^2)/3) := calc
    _ ≤ exp (-t*((1+δ)*m))*mgf Y μ t :=
      measure_ge_le_exp_mul_mgf _ ht Integrable.of_finite
    _ ≤ exp (-t*((1+δ)*m))*exp ((exp t-1)*m) := by gcongr; exact hmom _
    _ ≤ _ := by
      rw [← exp_add, exp_le_exp]
      have he := mul_le_mul_of_nonneg_right (exp_quadratic htab) hm
      dsimp [t] at he ⊢
      linarith only [he]
  have hlo : μ.real {ω | Y ω ≤ (1-δ)*m} ≤ exp (-(m*δ^2)/3) := calc
    _ ≤ exp (-(-t)*((1-δ)*m))*mgf Y μ (-t) :=
      measure_le_le_exp_mul_mgf _ (neg_nonpos.mpr ht) Integrable.of_finite
    _ ≤ exp (-(-t)*((1-δ)*m))*exp ((exp (-t)-1)*m) := by gcongr; exact hmom _
    _ ≤ _ := by
      rw [← exp_add, exp_le_exp]
      have he := mul_le_mul_of_nonneg_right (exp_quadratic (by simpa using htab : |-t| ≤ 1)) hm
      dsimp [t] at he ⊢
      linarith only [he]
  have hin : {ω | δ*m ≤ |Y ω - m|} ⊆ {ω | (1+δ)*m ≤ Y ω} ∪ {ω | Y ω ≤ (1-δ)*m} := by
    intro ω h
    change δ*m ≤ |Y ω - m| at h
    change (1+δ)*m ≤ Y ω ∨ Y ω ≤ (1-δ)*m
    rcases le_abs.mp h with h | h
    · left; linarith
    · right; linarith
  exact (measureReal_mono hin).trans ((measureReal_union_le _ _).trans (by linarith))

end
end FractionalTriangleDecomposition
