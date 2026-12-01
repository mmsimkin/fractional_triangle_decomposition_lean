import FractionalTriangleDecomposition.Incidence
import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

/-! # The probability space and the statement of Theorem 1.1 -/

namespace FractionalTriangleDecomposition

open Filter MeasureTheory Topology
open scoped Classical unitInterval ENNReal
noncomputable section

instance graphMeasurableSingleton {V : Type*} [Countable V] :
    MeasurableSingletonClass (SimpleGraph V) where
  measurableSet_singleton G := by
    rw [← SimpleGraph.edgeSet_injective.preimage_image {G}, Set.image_singleton]
    exact SimpleGraph.measurable_edgeSet (MeasurableSet.singleton _)

/-- Events on graphs of increasing order occur with high probability if their
probabilities under the independent-edge law converge to one. -/
def WithHighProbability (p : ℕ → I) (event : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) : Prop :=
  Tendsto (fun n => SimpleGraph.binomialRandom (Fin n) (p n) {G | event n G}) atTop (𝓝 1)

/-- The precise assertion of Theorem 1.1 of arXiv:2511.15877v2. -/
def TheoremOneOne : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ (p : ℕ → I),
    (∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(4/11 : ℝ) + ε) ≤ (p n : ℝ)) →
    WithHighProbability p (fun _ G => HasFractionalTriangleDecomposition G)

theorem WithHighProbability.mono {p : ℕ → I} {A B : ∀ n : ℕ, SimpleGraph (Fin n) → Prop}
    (hA : WithHighProbability p A) (hAB : ∀ᶠ n : ℕ in atTop, ∀ G, A n G → B n G) :
    WithHighProbability p B := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hA tendsto_const_nhds
  · filter_upwards [hAB] with n hn
    exact measure_mono (fun G h => hn G h)
  · exact Filter.Eventually.of_forall (fun _ => prob_le_one)

theorem withHighProbability_of_bad_bound (p : ℕ → I) (A : ∀ n : ℕ, SimpleGraph (Fin n) → Prop)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hbad : ∀ᶠ n : ℕ in atTop,
      (SimpleGraph.binomialRandom (Fin n) (p n)).real {G | ¬ A n G} ≤ b n) :
    WithHighProbability p A := by
  let μ := fun n => SimpleGraph.binomialRandom (Fin n) (p n)
  have h₀ : Tendsto (fun n => (μ n).real {G | ¬ A n G}) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) hbad hb
  have h₁ : Tendsto (fun n => (μ n).real {G | A n G}) atTop (𝓝 1) := by
    convert (tendsto_const_nhds (x := (1:ℝ))).sub h₀ using 1
    · funext n
      have h := probReal_compl_eq_one_sub (μ := μ n) (Set.toFinite {G | A n G}).measurableSet
      change (μ n).real {G | ¬ A n G} = _ at h
      linarith
    · simp
  simpa [WithHighProbability, μ, measureReal_def] using ENNReal.tendsto_ofReal h₁

theorem WithHighProbability.compl_real {p : ℕ → I} {A : ∀ n : ℕ, SimpleGraph (Fin n) → Prop}
    (h : WithHighProbability p A) :
    Tendsto (fun n => (SimpleGraph.binomialRandom (Fin n) (p n)).real {G | ¬A n G}) atTop (𝓝 0) := by
  have h₁ := (ENNReal.tendsto_toReal (by simp : (1:ℝ≥0∞) ≠ ⊤)).comp h
  have h₂ := (tendsto_const_nhds (x := (1:ℝ))).sub h₁
  simp only [ENNReal.toReal_one, sub_self] at h₂
  apply h₂.congr'
  filter_upwards with n
  exact (probReal_compl_eq_one_sub (Set.toFinite {G | A n G}).measurableSet).symm

theorem WithHighProbability.and {p : ℕ → I} {A B : ∀ n : ℕ, SimpleGraph (Fin n) → Prop}
    (hA : WithHighProbability p A) (hB : WithHighProbability p B) :
    WithHighProbability p (fun n G => A n G ∧ B n G) := by
  apply withHighProbability_of_bad_bound p _ (by simpa using hA.compl_real.add hB.compl_real)
  filter_upwards with n
  have he : {G | ¬(A n G ∧ B n G)} = {G | ¬A n G} ∪ {G | ¬B n G} := by ext; simp only [Set.mem_ofPred_eq, Set.mem_union]; tauto
  rw [he]
  exact measureReal_union_le _ _

theorem WithHighProbability.forall_finite {p : ℕ → I} {ι : Type*} [Fintype ι]
    {A : ι → ∀ n : ℕ, SimpleGraph (Fin n) → Prop}
    (hA : ∀ i, WithHighProbability p (A i)) :
    WithHighProbability p (fun n G => ∀ i, A i n G) := by
  have h (s : Finset ι) : WithHighProbability p (fun n G => ∀ i ∈ s, A i n G) := by
    induction s using Finset.induction_on with
    | empty => simp [WithHighProbability]
    | insert i s hi ih =>
      apply ((hA i).and ih).mono
      filter_upwards with n
      simp
  simpa using h Finset.univ

theorem completeGraph_hasFTD {V : Type*} [Fintype V] (h : 3 ≤ Fintype.card V) :
    HasFractionalTriangleDecomposition (⊤ : SimpleGraph V) := by
  let d := Fintype.card V - 2
  have hd : 0 < d := by dsimp [d]; omega
  refine ⟨fun _ => (d : ℝ)⁻¹, fun _ => by positivity, ?_⟩
  rintro ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
    have huv : (⊤ : SimpleGraph V).Adj u v := he
    rw [← pairTriangles_of_adj _ huv]
    simp only [Finset.sum_const, nsmul_eq_mul, card_pairTriangles _ huv]
    have hcard : Fintype.card ((⊤ : SimpleGraph V).commonNeighbors u v) = d := by
      convert SimpleGraph.card_commonNeighbors_top huv.ne using 1
    simp only [Fintype.card_eq_nat_card] at hcard ⊢
    rw [hcard]
    exact mul_inv_cancel₀ (by exact_mod_cast hd.ne' : (d : ℝ) ≠ 0)

/-- The `p = 1` case of Theorem 1.1. -/
theorem completeGraph_whp : WithHighProbability (fun _ => 1)
    (fun _ G => HasFractionalTriangleDecomposition G) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
  rw [SimpleGraph.binomialRandom_one, Measure.dirac_apply_of_mem]
  exact completeGraph_hasFTD (by simpa using hn)

end
end FractionalTriangleDecomposition
