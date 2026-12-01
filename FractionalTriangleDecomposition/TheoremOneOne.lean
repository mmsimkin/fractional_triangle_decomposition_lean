import FractionalTriangleDecomposition.AllLeaves
import FractionalTriangleDecomposition.ExceptionalPaths
import FractionalTriangleDecomposition.FinalEstimates
import FractionalTriangleDecomposition.OneWheelEvent
import FractionalTriangleDecomposition.RootedMoments

/-! # Fractional triangle decompositions of random graphs

Theorem 1.1 of Ghaura Mahabaduge and Michael Simkin. All events used by the
bowtie correction and the iterated wheel adjustment hold simultaneously.
-/

namespace FractionalTriangleDecomposition

open Filter Finset Real Pinwheel LayerDensity
open scoped Classical unitInterval
noncomputable section

/-- The graph estimates for the explicit construction hold simultaneously. -/
theorem construction_estimates_whp {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (p : ℕ → I) (hp : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-(4/11:ℝ)+ε) ≤ (p n:ℝ)) :
    WithHighProbability p (fun n G => ConstructionEstimates G (p n) ε (max 133 (fanCostConstant 16))) := by
  have hε₁ : ε < 1 := by linarith
  have nb := construction_neighborhoods hε p hp
  have sm := smallGadgetEvents_of_extensionLaw Rooted.extensionLaw hε hε₁ p hp
  have ow := oneWheelCounts_whp Rooted.extensionLaw hε hε₁ p hp
  have db := double_counts_whp Rooted.extensionLaw hε hε₁ p hp
  have tr := triple_counts_whp Rooted.extensionLaw hε hε₁ p hp
  have co := colored_completion_whp Rooted.extensionLaw hε hε₁ p hp
  have wh := Rooted.extensionLaw Wheel.pattern Wheel.root (11/4) ε (by norm_num)
    SingleGadgetDensity.wheel_density_root hε hε₁ p (by convert hp using 4; norm_num)
  apply (nb.and (sm.and (ow.and (db.and (tr.and (co.and wh)))))).mono
  have hs := eventually_const_mul_decay_le 4 (a := ε/7) (b := 0) (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℕ),hp,hs] with n hn hn' hs'
  intro G h
  obtain ⟨⟨hdeg,hmin,hcode,hpaths⟩,⟨hbt,hbs,hroot,hws⟩,how,hdb,htr,hco,hwh⟩ := h
  refine ⟨hdeg,hcode,hbt,hbs,how,hws,?_⟩
  let m := 2*(n:ℝ)^7*(p n:ℝ)^15
  let τ := (n:ℝ)^(-ε/7)
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hpₙ := (rpow_pos_of_pos hn₀ _).trans_le hn'
  have hm : 0 < m := by dsimp [m]; positivity
  have hτ : 0 ≤ τ := rpow_nonneg hn₀.le _
  have hsmall : τ ≤ 1/4 := by
    simp only [neg_zero, rpow_zero, ←neg_div] at hs'
    dsimp [τ]; linarith
  have hshort : (n:ℝ)^(-ε/6) ≤ τ := rpow_le_rpow_of_exponent_le hn₁ (by linarith)
  have hr (e : Edge G) : |((copiesOver G e).card:ℝ)-m| ≤ τ*m :=
    (hroot e).trans (mul_le_mul_of_nonneg_right hshort hm.le)
  have hu (e : Edge G) : ((copiesOver G e).card:ℝ) ≤ 2*m := by
    linarith only [(abs_le.mp (hr e)).2,mul_le_mul_of_nonneg_right hsmall hm.le,hm]
  have hh := wheelsThrough_bound hwh hτ (by simp [τ]) hu
  have hM₂ : 0 ≤ (n:ℝ)^13*(p n:ℝ)^31 := by positivity
  have hM₃ : 0 ≤ (n:ℝ)^20*(p n:ℝ)^46 := by positivity
  intro a
  obtain ⟨c₁,c₂,c₃,c₄,c₅,c₆⟩ := exceptional_deviations hpₙ.le hτ (by linarith)
    (by simpa only [Fintype.card_fin] using hshort) (fun z => by linarith [hmin z]) hco a
  have leaves := allLeaves_controlled a hM₂ hM₃ hτ hsmall (show 8*τ ≤ 16*τ by linarith)
    (fun z => by linarith [hmin z])
    (fun x φ => (hdb x φ).trans (mul_le_mul_of_nonneg_right hshort hM₂))
    (fun x φ => (htr x φ).trans (mul_le_mul_of_nonneg_right hshort hM₃))
    ⟨c₁,c₂,c₃,c₄,c₅,c₆⟩
  apply (fanCountCost_le a hm hτ (by linarith) (by norm_num : (0:ℝ) ≤ 16) hr hh (hpaths a) leaves).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hτ

/-- **Theorem 1.1.** For every fixed positive margin above the exponent
−4/11, the probability that G(n,p) admits a fractional triangle decomposition
tends to one. -/
theorem theoremOneOne : TheoremOneOne :=
  theoremOneOne_of_construction_estimates fun _ hε hε' p hp =>
    ⟨_,le_max_left _ _,construction_estimates_whp hε hε' p hp⟩

end
end FractionalTriangleDecomposition
