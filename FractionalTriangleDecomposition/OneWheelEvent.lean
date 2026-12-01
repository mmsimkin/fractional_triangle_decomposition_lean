import FractionalTriangleDecomposition.GadgetEvents
import FractionalTriangleDecomposition.PrefixTypicality
import FractionalTriangleDecomposition.NeighborhoodConcentration

/-! # The one-wheel counting hypotheses hold with high probability

Apply Corollary 4.3 to the seven extended root sets and combine the resulting
counts with the pinwheel root concentration and the codegrees from Claim 5.1.
-/

namespace FractionalTriangleDecomposition
open Filter
open scoped Classical unitInterval
noncomputable section

theorem oneWheelCounts_whp (law : Rooted.ExtensionLaw) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (p : ℕ → I) (hp : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-(4/11:ℝ)+ε) ≤ (p n:ℝ)) :
    WithHighProbability p (fun n G => Pinwheel.OneWheelCounts G (2*(n:ℝ)^7*(p n:ℝ)^15)
      (n*(p n:ℝ)^2) ((n:ℝ)^(-ε/6))) := by
  have hbase : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-(4/11:ℝ)) ≤ (p n:ℝ) := by
    filter_upwards [hp,eventually_ge_atTop (1:ℕ)] with n h hn
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)).trans h
  have htyp := WithHighProbability.forall_finite (ι := Fin 7) (p := p) fun i =>
    law Wheel.pattern (Wheel.expanded i.castSucc) (11/4) ε (by norm_num)
      (Wheel.expanded_density i) hε hε' p (by convert hp using 4; norm_num)
  have hneigh := Neighborhood.degree_codegree_whp p hbase
  have hroot := smallGadgetEvents_of_extensionLaw law hε hε' p hp
  apply (htyp.and (hroot.and hneigh)).mono
  have hsize := ((tendsto_rpow_atTop (show 0 < (3/11:ℝ) by norm_num)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (48:ℝ))
  have hη := eventually_const_mul_decay_le 8 (a := ε/6) (b := 0) (by positivity)
  have herr := eventually_const_mul_decay_le 8 (a := 1/10) (b := 0) (by norm_num)
  filter_upwards [hsize,hη,herr,hbase,eventually_ge_atTop (1:ℕ)] with n hsize hη herr hp0 hn
  intro G hG
  obtain ⟨hcomp,hgadget,_,hcodeg⟩ := hG
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hp' := (p n).property.1
  have hd : 48 ≤ n*(p n:ℝ)^2 := by
    calc
      _ ≤ (n:ℝ)^(3/11:ℝ) := hsize
      _ = n*((n:ℝ)^(-(4/11:ℝ)))^2 := by
        rw [← Real.rpow_two ((n:ℝ)^_), ← Real.rpow_mul hn'.le]
        conv_rhs => lhs; rw [← Real.rpow_one (n:ℝ)]
        rw [← Real.rpow_add hn']
        congr 1
        norm_num
      _ ≤ _ := by gcongr
  simp only [neg_zero,Real.rpow_zero,←neg_div] at hη herr
  apply Pinwheel.oneWheelCounts_of_completions (by positivity) hd (by linarith) hgadget.2.2.1
  · intro u v huv
    have h := abs_le.mp (hcodeg u v huv.ne)
    have hscale : 0 ≤ (n:ℝ)*(p n:ℝ)^2 := by positivity
    have hprod := mul_le_mul_of_nonneg_right (show (n:ℝ)^(-(1:ℝ)/10) ≤ 1/8 by linarith) hscale
    simp only [Pinwheel.commonVertices,Set.toFinset_card,Fintype.card_eq_nat_card] at *
    constructor <;> linarith [h.1,h.2]
  · intro e i hi
    have hlt : i.val < 7 := by
      have hval : i.val ≠ 7 := fun h => hi (Fin.ext h)
      omega
    obtain ⟨j,rfl⟩ : ∃ j : Fin 7, j.castSucc = i := ⟨⟨i.val,hlt⟩,Fin.ext rfl⟩
    let C := (n:ℝ)^(6-Wheel.depth j.castSucc)*(p n:ℝ)^(13-2*Wheel.depth j.castSucc)
    refine ⟨C,by dsimp [C]; positivity,?_⟩
    intro ρ hρ x hx
    obtain ⟨φ,hφ⟩ := Pinwheel.completions_eq_rooted e j.castSucc hi ρ hρ x hx
    rw [hφ]
    have h := (hcomp j).counts φ
    simp only [Wheel.expanded_scale,Fintype.card_fin] at h
    dsimp only [C]
    convert! h using 1

end
end FractionalTriangleDecomposition
