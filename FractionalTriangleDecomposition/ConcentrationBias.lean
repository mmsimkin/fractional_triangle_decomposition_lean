import FractionalTriangleDecomposition.ConcentrationFamilies

/-! # Comparing the first moment to the leading term in Corollary 4.3 -/

namespace FractionalTriangleDecomposition.Rooted

open Finset Filter Real
open scoped Classical Topology unitInterval
noncomputable section

variable {U : Type} [Fintype U] {S : Finset U}

private theorem descending_bias (s m n : ℕ) (hn : s+m ≤ n) (hn₀ : 0 < n) :
    (1 - (m:ℝ)*(s+m)/n)*(n:ℝ)^m ≤ ((n-s).descFactorial m : ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn₀
  have hsn : (s:ℝ)+m ≤ n := by exact_mod_cast hn
  have hB := one_add_mul_le_pow (a := -((s:ℝ)+m)/n)
    (by rw [le_div_iff₀ hp]; linarith : (-2:ℝ) ≤ -((s:ℝ)+m)/n) m
  calc
    _ = (1+m*(-((s:ℝ)+m)/n))*(n:ℝ)^m := by ring
    _ ≤ (1 + -((s:ℝ)+m)/n)^m * (n:ℝ)^m := by gcongr
    _ = ((n:ℝ) - (s+m))^m := by rw [← mul_pow]; congr 1; field_simp; ring
    _ = ((n-(s+m) : ℕ):ℝ)^m := by rw [Nat.cast_sub hn, Nat.cast_add]
    _ ≤ _ := by
      exact_mod_cast (Nat.pow_le_pow_left (show n-(s+m) ≤ n-s+1-m by omega) m).trans
        (Nat.pow_sub_le_descFactorial _ _)

private theorem mean_full_bias (H : SimpleGraph U) {n : ℕ} (φ : S ↪ Fin n) (p : I)
    (hn : Fintype.card U ≤ n) (hn₀ : 0 < n) :
    |familyMean H (family φ none) p - scale H S n p| ≤
      ((Fintype.card U : ℝ)^2/n)*scale H S n p := by
  let m := Fintype.card U-S.card
  have hS := S.card_le_univ
  have hm : S.card+m = Fintype.card U := by dsimp [m]; omega
  have hmul : (m:ℝ)*(S.card+m) ≤ (Fintype.card U:ℝ)^2 := by
    have h₁ : (m:ℝ) ≤ Fintype.card U := by exact_mod_cast Nat.sub_le _ _
    have h₂ : (S.card:ℝ)+m = Fintype.card U := by exact_mod_cast hm
    rw [h₂, sq]
    gcongr
  rw [abs_of_nonpos (sub_nonpos.mpr (familyMean_le_scale _ _ p.2.1))]
  have hpr := pow_nonneg p.2.1 (rootedEdges H S).card
  have h := descending_bias S.card m n (hm ▸ hn) hn₀
  have hc : familyMean H (family φ none) p =
      ((n-S.card).descFactorial m:ℝ)*(p:ℝ)^(rootedEdges H S).card := by
    simpa only [Fintype.card_fin] using familyMean_none H φ (p:ℝ)
  rw [hc]
  change -(_ - (n:ℝ)^m*(p:ℝ)^_) ≤ _*((n:ℝ)^m*(p:ℝ)^_)
  have h' := mul_le_mul_of_nonneg_right h hpr
  have hn' : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hcoeff := div_le_div_of_nonneg_right hmul hn'
  nlinarith only [h', mul_le_mul_of_nonneg_right hcoeff
    (mul_nonneg (pow_nonneg hn' m) hpr)]

private theorem card_meeting {n : ℕ} (φ : S ↪ Fin n) (v : Fin n) (hv : v ∉ Set.range φ) :
    (family φ (some v)).card ≤ (Fintype.card U-S.card)*n^(Fintype.card U-S.card-1) := by
  let B : Finset {x : Fin n // x ∉ Set.range φ} := {⟨v,hv⟩}
  let D := {u : U // u ∉ S}
  let R := {x : Fin n // x ∉ Set.range φ}
  have h (c : Candidate φ) (hc : c ∈ family φ (some v)) : (B : Set R) ⊆ Set.range c := by
    let _ : DecidableEq (Fin n) := Classical.decEq _
    obtain ⟨u, hu⟩ := (mem_filter.mp hc).2
    by_cases hS : u ∈ S
    · exact False.elim (hv ⟨⟨u,hS⟩, (embed_root φ c ⟨u,hS⟩).symm.trans hu⟩)
    · intro x hx
      obtain rfl : x = (⟨v,hv⟩ : R) := mem_singleton.mp hx
      refine ⟨⟨u,hS⟩, Subtype.ext ?_⟩
      change (if h : u ∈ S then φ ⟨u,h⟩ else (c ⟨u,h⟩).1) = v at hu
      simpa only [dif_neg hS] using hu
  have h₁ : Fintype.card D = Fintype.card U-S.card := by
    change Fintype.card ((S : Set U)ᶜ : Set U) = _
    rw [Fintype.card_compl_set]
    simp
  have h₂ : Fintype.card R = n-S.card := by
    change Fintype.card ((Set.range φ)ᶜ : Set (Fin n)) = _
    rw [Fintype.card_compl_set, Fintype.card_range]
    simp
  calc
    _ ≤ Fintype.card {c : D ↪ R // (B : Set R) ⊆ Set.range c} := by
      rw [← Fintype.card_coe (family φ (some v))]
      exact Fintype.card_le_of_injective (fun c => ⟨c.val,h _ c.2⟩)
        (fun a b hab => Subtype.ext (congrArg (fun z : {c : D ↪ R // (B : Set R) ⊆ Set.range c} => z.val) hab))
    _ ≤ _ := card_embeddings_hitting B
    _ ≤ _ := by
      rw [h₁, h₂]
      simp only [B, card_singleton, Nat.descFactorial_one]
      gcongr
      exact Nat.sub_le _ _

private theorem mean_through_le (H : SimpleGraph U) {n : ℕ} (hn : 0 < n)
    (φ : S ↪ Fin n) (v : Fin n) (hv : v ∉ Set.range φ) (p : I) :
    familyMean H (family φ (some v)) p ≤ (Fintype.card U : ℝ)/n * scale H S n p := by
  let m := Fintype.card U-S.card
  have h := card_meeting φ v hv
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm' : (m:ℝ) ≤ Fintype.card U := by exact_mod_cast Nat.sub_le _ _
  have hcard : ((family φ (some v)).card:ℝ) ≤ (Fintype.card U:ℝ)/n*(n:ℝ)^m := by
    have h' : ((family φ (some v)).card:ℝ) ≤ m*(n:ℝ)^(m-1) := by exact_mod_cast h
    by_cases hm : m = 0
    · rw [hm] at h' ⊢
      simp only [Nat.cast_zero, zero_mul] at h'
      exact h'.trans (by positivity)
    · rw [div_mul_eq_mul_div, le_div_iff₀ hn']
      calc
        _ ≤ m*(n:ℝ)^(m-1)*n := by gcongr
        _ = m*(n:ℝ)^m := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
        _ ≤ _ := by gcongr
  unfold familyMean scale
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcard (pow_nonneg p.2.1 _)


private theorem absorb_powers (a b : ℝ) (hab : a < b) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^a ≤ (n:ℝ)^b := by
  have h := ((tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn'
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn'
  rw [show b = (b-a)+a by ring, rpow_add hn₀]
  exact mul_le_mul_of_nonneg_right hn (rpow_nonneg hn₀.le _)

/-- Converting concentration about the exact finite means to both
conclusions of Corollary 4.3. -/
theorem typical_of_family_concentration (H : SimpleGraph U) (S : Finset U) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1) (p : ℕ → I) (h : FamilyConcentration H S ε p) :
    WithHighProbability p (fun n G => Typical H S G (p n) ε) := by
  apply h.mono
  filter_upwards [eventually_ge_atTop (Fintype.card U), eventually_ge_atTop 1,
    absorb_powers (-1) (-ε/5) (by linarith) ((Fintype.card U:ℝ)^2),
    absorb_powers (-1) (-ε/5) (by linarith) (Fintype.card U:ℝ),
    absorb_powers (-ε/5) (-ε/6) (by linarith) 2,
    absorb_powers (-ε/5) (-ε/7) (by linarith) 4,
    absorb_powers (-ε/6) 0 (by linarith) 2] with n hn hn₀ h₁ h₂ h₃ h₄ h₅
  intro G hG
  let m := scale H S n (p n)
  have hp₀ := (p n).2.1
  have hm : 0 ≤ m := by dsimp [m,scale]; positivity
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn₀
  rw [Real.rpow_neg_one, ← div_eq_mul_inv] at h₁ h₂
  rw [Real.rpow_zero] at h₅
  have hcounts (φ : S ↪ Fin n) : |(count H G φ:ℝ)-m| ≤ (n:ℝ)^(-ε/6)*m := by
    have ha := hG φ none
    rw [familyCount_none] at ha
    have hb := (mean_full_bias H φ (p n) hn hn₀).trans (mul_le_mul_of_nonneg_right h₁ hm)
    have hc := abs_sub_le ((count H G φ):ℝ) (familyMean H (family φ none) (p n)) m
    linarith only [ha, hb, hc, mul_le_mul_of_nonneg_right h₃ hm]
  refine ⟨fun φ => by simpa [m] using hcounts φ, ?_⟩
  intro φ v hv
  have ha := (abs_le.mp (hG φ (some v))).2
  rw [familyCount_some] at ha
  have hb := (mean_through_le H hn₀ φ v hv (p n)).trans (mul_le_mul_of_nonneg_right h₂ hm)
  have hc := (abs_le.mp (hcounts φ)).1
  have hhalf : m ≤ 2*(count H G φ:ℝ) := by
    linarith only [hc, mul_le_mul_of_nonneg_right h₅ hm]
  simp only [Fintype.card_fin]
  have he : (n:ℝ)^(-ε/7) ≥ 0 := rpow_nonneg hn'.le _
  linarith only [ha, hb, mul_le_mul_of_nonneg_right h₄ hm,
    mul_le_mul_of_nonneg_left hhalf he]

end
end FractionalTriangleDecomposition.Rooted
