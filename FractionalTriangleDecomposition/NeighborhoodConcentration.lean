import FractionalTriangleDecomposition.NeighborhoodProbability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Uniform bounds on degrees and codegrees in G(n,p) -/

namespace FractionalTriangleDecomposition

open Filter Topology MeasureTheory Real Finset
open scoped Classical unitInterval
noncomputable section

/-- A union bound polynomial in n preserves stretched-exponential decay. -/
theorem polynomial_exp_decay (r : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n:ℝ)^r * exp (-c * (n:ℝ)^b)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r/b) c hc).comp
    ((tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop)
  apply h.congr'
  filter_upwards with n
  simp only [Function.comp_apply, ← Real.rpow_mul (Nat.cast_nonneg n),
    show b*((r:ℝ)/b) = r by field_simp, Real.rpow_natCast]

namespace Neighborhood

/-- Pointwise error probability once the loss of the root vertices has been
absorbed into the allowed relative error. -/
theorem tail_bound {n r : ℕ} (S : Finset (Fin n)) (hr : S.card = r) (p : I)
    {a : ℝ} (hn : 1 ≤ (n:ℝ)) (ha : 0 ≤ a)
    (hroot : 2*(r:ℝ) ≤ n*(n:ℝ)^(-a)) (hsize : 2*r ≤ n)
    (hp : (n:ℝ)^(-(4/11:ℝ)) ≤ (p:ℝ)) :
    (SimpleGraph.binomialRandom (Fin n) p).real
      {G | (n:ℝ)^(-a)*(n*(p:ℝ)^r) < |((neighbors G S).card:ℝ)-n*(p:ℝ)^r|} ≤
        2*exp (-(1/24:ℝ)*(n:ℝ)^(1-4/11*(r:ℝ)-2*a)) := by
  let η := (n:ℝ)^(-a)
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hη : 0 < η := rpow_pos_of_pos hn₀ _
  have hη₁ : η ≤ 1 := by
    simpa [η] using Real.rpow_le_rpow_of_exponent_le hn (show -a ≤ 0 by linarith)
  let m := ((n:ℝ)-r)*(p:ℝ)^r
  have hmn : (n:ℝ)-r = ↑(n-r) := (Nat.cast_sub (by omega)).symm
  have hpr : 0 ≤ (p:ℝ)^r := pow_nonneg p.property.1 _
  have htail := neighbors_chernoff p S (δ := η/2) (by positivity) (by linarith)
  simp only [Fintype.card_fin, hr, ← hmn] at htail
  change _ ≤ 2*exp (-(m*(η/2)^2)/3) at htail
  refine le_trans (measureReal_mono (μ := SimpleGraph.binomialRandom (Fin n) p) (s₂ := {G | η/2*m ≤ |((neighbors G S).card:ℝ)-m|}) ?_)
    (htail.trans ?_)
  · intro G h
    change η*(n*(p:ℝ)^r) < |((neighbors G S).card:ℝ)-n*(p:ℝ)^r| at h
    have hshift : |m - n*(p:ℝ)^r| = r*(p:ℝ)^r := by
      dsimp [m]; rw [sub_mul]; ring_nf; simp [abs_mul, abs_of_nonneg hpr]
    have htri := abs_sub_le ((neighbors G S).card:ℝ) m (n*(p:ℝ)^r)
    rw [hshift] at htri
    have h₁ := mul_le_mul_of_nonneg_right hroot hpr
    change 2*(r:ℝ)*(p:ℝ)^r ≤ (n:ℝ)*η*(p:ℝ)^r at h₁
    change η/2*m ≤ _
    dsimp [m]
    nlinarith [mul_nonneg (mul_nonneg hη.le (Nat.cast_nonneg r)) hpr]
  · gcongr 2*Real.exp ?_
    have hpn := pow_le_pow_left₀ (Real.rpow_nonneg hn₀.le _) hp r
    have h₁ : (n:ℝ)/2*(p:ℝ)^r ≤ m := by
      apply mul_le_mul_of_nonneg_right _ hpr
      linarith [show 2*(r:ℝ) ≤ n by exact_mod_cast hsize]
    have hpow : (n:ℝ)^(1-4/11*(r:ℝ)-2*a) = n*((n:ℝ)^(-(4/11:ℝ)))^r*η^2 := by
      dsimp [η]
      rw [show (1-4/11*(r:ℝ)-2*a) = (1 + (-(4/11:ℝ))*r) + (-a)*2 by ring,
        Real.rpow_add hn₀, Real.rpow_add hn₀, Real.rpow_one, Real.rpow_mul hn₀.le,
        Real.rpow_mul hn₀.le, Real.rpow_two, Real.rpow_natCast]
    rw [hpow]
    have hh := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hpn (show 0 ≤ (n:ℝ)/2 by positivity)).trans h₁)
      (sq_nonneg η)
    linarith only [hh]

def NeighborhoodEstimate (n r : ℕ) (a p : ℝ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), S.card = r →
    |((neighbors G S).card:ℝ) - n*p^r| ≤ (n:ℝ)^(-a)*(n*p^r)

/-- All r-tuples satisfy the common-neighbor estimate simultaneously. -/
theorem neighborhoods_whp (r : ℕ) (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1)
    (hb : 0 < 1-4/11*(r:ℝ)-2*a)
    (p : ℕ → I) (hp : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-(4/11:ℝ)) ≤ (p n:ℝ)) :
    WithHighProbability p (fun n G => NeighborhoodEstimate n r a (p n) G) := by
  let b := 1-4/11*(r:ℝ)-2*a
  let tail := fun n : ℕ => 2*exp (-(1/24:ℝ)*(n:ℝ)^b)
  have hlim := (polynomial_exp_decay r hb (show (0:ℝ)<1/24 by norm_num)).const_mul 2
  refine withHighProbability_of_bad_bound p _ (b := fun n => (n:ℝ)^r*tail n) ?_ ?_
  · simpa [tail, b, mul_left_comm] using hlim
  have hroot := ((tendsto_rpow_atTop (show 0 < 1-a by linarith)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2*(r:ℝ)))
  filter_upwards [hp, hroot, eventually_ge_atTop (2*r), eventually_ge_atTop (1:ℕ)]
    with n hpn hroots hn₂ hn₁
  have hn : (1:ℝ) ≤ n := by exact_mod_cast hn₁
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hr' : 2*(r:ℝ) ≤ n*(n:ℝ)^(-a) := by
    simpa [Function.comp_apply, sub_eq_add_neg, Real.rpow_add hn₀] using hroots
  let roots := (univ : Finset (Fin n)).powersetCard r
  let B := fun S : Finset (Fin n) => {G : SimpleGraph (Fin n) |
    (n:ℝ)^(-a)*(n*(p n:ℝ)^r) < |((neighbors G S).card:ℝ)-n*(p n:ℝ)^r|}
  have hsub : {G | ¬NeighborhoodEstimate n r a (p n) G} ⊆ ⋃ S ∈ roots, B S := by
    intro G h
    change ¬ ∀ S : Finset (Fin n), S.card = r → _ at h
    push Not at h
    obtain ⟨S,hS,he⟩ := h
    exact Set.mem_iUnion.mpr ⟨S, Set.mem_iUnion.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _, hS⟩, he⟩⟩
  calc
    _ ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ _ := measureReal_biUnion_finset_le roots B
    _ ≤ ∑ _S ∈ roots, tail n := Finset.sum_le_sum fun S hS =>
      tail_bound S (mem_powersetCard.mp hS).2 (p n) hn ha hr' hn₂ hpn
    _ ≤ _ := by
      simp only [roots, sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n r) (by positivity : 0 ≤ tail n)

theorem neighbors_singleton {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) :
    neighbors G {u} = G.neighborFinset u := by
  ext v
  simp only [neighbors, mem_filter, mem_univ, true_and, mem_singleton,
    forall_eq, SimpleGraph.mem_neighborFinset]
  exact ⟨And.right, fun h => ⟨h.ne.symm,h⟩⟩

theorem card_neighbors_pair {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    (neighbors G {u,v}).card = Fintype.card (G.commonNeighbors u v) := by
  rw [← Set.toFinset_card]
  congr 1
  ext z
  simp only [neighbors, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
    forall_eq_or_imp, forall_eq, Set.mem_toFinset, SimpleGraph.mem_commonNeighbors]
  constructor
  · exact And.right
  · intro h
    exact ⟨fun h' => h'.elim h.1.ne.symm h.2.ne.symm,h⟩

/-- Claim 5.1 with the exponents 1/5 and 1/10 from the paper. -/
theorem degree_codegree_whp (p : ℕ → I)
    (hp : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-(4/11:ℝ)) ≤ (p n:ℝ)) :
    WithHighProbability p (fun n G =>
      (∀ u, |(G.degree u:ℝ) - n*(p n:ℝ)| ≤ (n:ℝ)^(-(1:ℝ)/5)*(n*(p n:ℝ))) ∧
      ∀ u v, u ≠ v → |(Fintype.card (G.commonNeighbors u v):ℝ) - n*(p n:ℝ)^2| ≤
        (n:ℝ)^(-(1:ℝ)/10)*(n*(p n:ℝ)^2)) := by
  have h₁ := neighborhoods_whp 1 (1/5) (by norm_num) (by norm_num) (by norm_num) p hp
  have h₂ := neighborhoods_whp 2 (1/10) (by norm_num) (by norm_num) (by norm_num) p hp
  apply (h₁.and h₂).mono
  filter_upwards with n
  intro G hG
  constructor
  · intro u
    simpa only [neighbors_singleton, SimpleGraph.card_neighborFinset_eq_degree, pow_one, neg_div]
      using hG.1 {u} (by simp)
  · intro u v huv
    have h := hG.2 {u,v} (by simp [huv])
    have hc := card_neighbors_pair G u v
    simp only [Fintype.card_eq_nat_card] at hc ⊢
    rw [← hc]
    simp only [neg_div] at h ⊢
    convert! h using 1
    congr 8
    exact Subsingleton.elim _ _

end Neighborhood
end
end FractionalTriangleDecomposition
