import FractionalTriangleDecomposition.Concentration
import FractionalTriangleDecomposition.ConcentrationBias
import FractionalTriangleDecomposition.NeighborhoodConcentration

/-! # Uniformity over root maps and deleted vertices in Corollary 4.3 -/

namespace FractionalTriangleDecomposition.Rooted

open MeasureTheory Filter Finset Real
open scoped Classical Topology unitInterval
noncomputable section

variable {U : Type} [Fintype U]

/-- A polynomial factor for all root injections and all choices of the
optional distinguished vertex. Applies to both exponential and moment tails. -/
theorem family_concentration_of_tail (H : SimpleGraph U) (S : Finset U) (ε : ℝ) (p : ℕ → I)
    (q : ℕ → ℝ) (hnn : ∀ n, 0 ≤ q n)
    (hlim : Tendsto (fun n : ℕ => (n:ℝ)^(S.card+1)*q n) atTop (𝓝 0))
    (h : ∀ᶠ n : ℕ in atTop, ∀ (φ : S ↪ Fin n) (v : Option (Fin n)),
      (SimpleGraph.binomialRandom (Fin n) (p n)).real {G |
        (n:ℝ)^(-ε/5)*scale H S n (p n) <
          |(familyCount H φ (family φ v) G : ℝ) - familyMean H (family φ v) (p n)|} ≤ q n) :
    FamilyConcentration H S ε p := by
  apply withHighProbability_of_bad_bound _ _ (b := fun n => 2*((n:ℝ)^(S.card+1)*q n))
  · simpa using hlim.const_mul 2
  filter_upwards [h, eventually_ge_atTop 1] with n htail hn
  let Idx :=  (S ↪ Fin n) × Option (Fin n)
  let bad := fun i : Idx => {G : SimpleGraph (Fin n) | (n:ℝ)^(-ε/5)*scale H S n (p n) <
    |(familyCount H i.1 (family i.1 i.2) G : ℝ) - familyMean H (family i.1 i.2) (p n)|}
  calc
    _ ≤ (SimpleGraph.binomialRandom (Fin n) (p n)).real (⋃ i ∈ (univ : Finset Idx), bad i) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro G hG
      change ¬∀ φ v, _ ≤ _ at hG
      push Not at hG
      obtain ⟨φ,v,hv⟩ := hG
      exact Set.mem_iUnion.mpr ⟨(φ,v), Set.mem_iUnion.mpr ⟨mem_univ _, hv⟩⟩
    _ ≤ _ := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i : Idx, q n := sum_le_sum fun i _ => htail i.1 i.2
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (hnn n)
      have h₁ : Fintype.card Idx ≤ n^S.card*(2*n) := by
        simp only [Idx, Fintype.card_prod, Fintype.card_option, Fintype.card_embedding_eq,
          Fintype.card_fin, Fintype.card_coe]
        exact Nat.mul_le_mul (Nat.descFactorial_le_pow ..) (by omega)
      have h₂ : n^S.card*(2*n) = 2*n^(S.card+1) := by ring
      exact_mod_cast h₁.trans_eq h₂

/-- The union bound in the Kim–Vu proof of Corollary 4.3. -/
theorem kimVu_family_concentration (hKV : KimVu) (H : SimpleGraph U) (S : Finset U) (α ε : ℝ)
    (hα : 0 < α) (hd : Density H S α) (hε : 0 < ε) (p : ℕ → I)
    (hp : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-1/α+ε) ≤ (p n:ℝ)) :
    FamilyConcentration H S ε p := by
  let k := max (rootedEdges H S).card 1
  let b := ε/(12*k)
  have hk : 1 ≤ k := le_max_right ..
  have hk₀ : 0 < (k:ℝ) := by exact_mod_cast hk
  have hb : 0 < b := by dsimp [b]; positivity
  let C : ℝ := 2*exp 2*2^k
  let q := fun n : ℕ => C*(n:ℝ)^(2*k)*exp (-(n:ℝ)^b)
  apply family_concentration_of_tail H S ε p q
  · intro n; dsimp [q,C]; positivity
  · have h := (polynomial_exp_decay (S.card+1+2*k) hb (show (0:ℝ)<1 by norm_num)).const_mul C
    simpa [q, pow_add, mul_assoc, mul_left_comm, mul_comm] using h
  filter_upwards [family_tail hKV H S hα hε hd, hp, eventually_ge_atTop 1] with n htail hpn hn
  intro φ v
  apply (htail φ (family φ v) (p n) hpn).trans
  have hsym : Fintype.card (Sym2 (Fin n)) ≤ n*n := by
    simpa using Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin n))
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h' : (Fintype.card (Sym2 (Fin n)):ℝ)+1 ≤ 2*(n:ℝ)^2 := by
    nlinarith [show (Fintype.card (Sym2 (Fin n)):ℝ) ≤ (n:ℝ)*n by exact_mod_cast hsym,
      mul_self_le_mul_self zero_le_one hn']
  dsimp only [q]
  rw [show C*(n:ℝ)^(2*k) = 2*exp 2*(2*(n:ℝ)^2)^k by simp [C, mul_pow, pow_mul, mul_assoc]]
  gcongr

/-- Corollary 4.3, from the external inequality of Kim and Vu (Theorem 4.2). -/
theorem extensionLaw_of_kimVu (hKV : KimVu) : ExtensionLaw := by
  intro U inst H S α ε hα hd hε hε' p hp
  exact typical_of_family_concentration H S hε hε' p
    (kimVu_family_concentration hKV H S α ε hα hd hε p hp)

end
end FractionalTriangleDecomposition.Rooted
