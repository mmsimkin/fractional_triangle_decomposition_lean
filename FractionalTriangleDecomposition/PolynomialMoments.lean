import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Products of centered Bernoulli monomials

The moment computation only needs the joint success probabilities of finite edge sets.
A tuple with an isolated monomial contributes zero to the centered moment.
-/

namespace FractionalTriangleDecomposition.PolynomialMoments

open MeasureTheory Finset
open scoped Classical
noncomputable section

variable {Ω J I : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Set J) (p : ℝ)

def indicator (A : Finset J) (ω : Ω) : ℝ := if (A : Set J) ⊆ X ω then 1 else 0

def centered (A : Finset J) (ω : Ω) : ℝ := indicator X A ω - p^A.card

def moment (A : Finset J) (s : Finset I) (F : I → Finset J) : ℝ :=
  ∫ ω, indicator X A ω * ∏ i ∈ s, centered X p (F i) ω ∂μ

omit [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω] in
theorem indicator_union (A B : Finset J) (ω : Ω) :
    indicator X (A ∪ B) ω = indicator X A ω * indicator X B ω := by
  simp only [indicator, coe_union, Set.union_subset_iff]
  split_ifs <;> simp_all

theorem moment_insert (A : Finset J) {i : I} {s : Finset I} (hi : i ∉ s) (F : I → Finset J) :
    moment μ X p A (insert i s) F =
      moment μ X p (A ∪ F i) s F - p^(F i).card * moment μ X p A s F := by
  simp only [moment, Finset.prod_insert hi]
  rw [← integral_const_mul, ← integral_sub Integrable.of_finite Integrable.of_finite]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [indicator_union, centered]
  ring

variable {μ X p}
variable (allowed : Finset J)
    (hmean : ∀ A ⊆ allowed, ∫ ω, indicator X A ω ∂μ = p^A.card)

include hmean in
/-- Factoring off disjoint prescribed edges remains valid when the other
factors are dependent centered monomials. -/
theorem moment_disjoint (D A : Finset J) (s : Finset I) (F : I → Finset J)
    (hD : D ⊆ allowed) (hA : A ⊆ allowed) (hF : ∀ i ∈ s, F i ⊆ allowed)
    (hdis : Disjoint D (A ∪ s.biUnion F)) :
    moment μ X p (D ∪ A) s F = p^D.card * moment μ X p A s F := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    have hda : Disjoint D A := by simpa using hdis
    simp [moment, hmean _ (union_subset hD hA), hmean _ hA, card_union_of_disjoint hda, pow_add]
  | insert i s hi ih =>
    have hf := hF i (mem_insert_self _ _)
    have hs := fun j hj => hF j (mem_insert_of_mem hj)
    have hdis' : Disjoint D ((A ∪ F i) ∪ s.biUnion F) := by
      simpa [union_assoc] using hdis
    have hdis'' : Disjoint D (A ∪ s.biUnion F) :=
      hdis'.mono_right (union_subset_union_left (subset_union_left (s₂ := F i)))
    rw [moment_insert _ _ _ _ hi, moment_insert _ _ _ _ hi, union_assoc,
      ih _ (union_subset hA hf) hs hdis', ih _ hA hs hdis'']
    ring

include hmean in
theorem moment_zero_of_isolated (s : Finset I) (F : I → Finset J) (hF : ∀ i ∈ s, F i ⊆ allowed)
    (i : I) (hi : i ∈ s) (his : ∀ j ∈ s, j ≠ i → Disjoint (F i) (F j)) :
    moment μ X p ∅ s F = 0 := by
  have hd : Disjoint (F i) (∅ ∪ (s.erase i).biUnion F) := by
    simp only [empty_union, disjoint_biUnion_right]
    intro j hj
    exact his j (mem_of_mem_erase hj) (ne_of_mem_erase hj)
  have hh := moment_disjoint allowed hmean (F i) ∅ (s.erase i) F (hF i hi) (empty_subset _)
    (fun j hj => hF j (mem_of_mem_erase hj)) hd
  rw [← insert_erase hi, moment_insert _ _ _ _ (notMem_erase _ _), empty_union]
  simpa using sub_eq_zero.mpr (by simpa using hh)

include hmean in
theorem moment_abs_le (hp : 0 ≤ p) (hp' : p ≤ 1)
    (A : Finset J) (s : Finset I) (F : I → Finset J)
    (hA : A ⊆ allowed) (hF : ∀ i ∈ s, F i ⊆ allowed) :
    |moment μ X p A s F| ≤ 2^s.card * p^(A ∪ s.biUnion F).card := by
  induction s using Finset.induction_on generalizing A with
  | empty => simp [moment, hmean _ hA, abs_of_nonneg (pow_nonneg hp _)]
  | insert i s hi ih =>
    have hs := fun j hj => hF j (mem_insert_of_mem hj)
    have h₁ := ih (A ∪ F i) (union_subset hA (hF i (mem_insert_self _ _))) hs
    have h₂ := ih A hA hs
    have hcard : ((A ∪ F i) ∪ s.biUnion F).card ≤ (F i).card + (A ∪ s.biUnion F).card := by
      simpa [union_assoc, union_left_comm, union_comm] using card_union_le (F i) (A ∪ s.biUnion F)
    have hpowers := pow_le_pow_of_le_one hp hp' hcard
    rw [pow_add] at hpowers
    rw [moment_insert _ _ _ _ hi, card_insert_of_notMem hi, biUnion_insert, ← union_assoc, pow_succ]
    apply (abs_sub_le _ 0 _).trans
    rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg (pow_nonneg hp _)]
    nlinarith [mul_le_mul_of_nonneg_left h₂ (pow_nonneg hp (F i).card),
      mul_le_mul_of_nonneg_left hpowers (show 0 ≤ (2:ℝ)^s.card by positivity)]

end
end FractionalTriangleDecomposition.PolynomialMoments
