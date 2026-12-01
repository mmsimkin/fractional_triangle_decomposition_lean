import FractionalTriangleDecomposition.GadgetRoots
import FractionalTriangleDecomposition.GadgetSupport

/-! # High-probability bowtie and pinwheel properties from Corollary 4.3 -/

namespace FractionalTriangleDecomposition
open Filter SingleGadgetDensity
open scoped Classical unitInterval
noncomputable section

/-- Items (3), (4), (5), and (7), with the numerical bounds used in the
construction. For the bowtie the density parameter is 2 and the margin is
3/25, giving the paper's exponent 0.02. -/
theorem smallGadgetEvents_of_extensionLaw (law : Rooted.ExtensionLaw)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) (p : ℕ → I)
    (hp : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-(4/11:ℝ)+ε) ≤ (p n:ℝ)) :
    WithHighProbability p (fun n G =>
      (∀ u v, u ≠ v → (n:ℝ)^5*(p n:ℝ)^10/2 ≤ ((bowtiesAt G u v).card : ℝ)) ∧
      (∀ t, ∑ u, ∑ v, bowtieSupport G u v t ≤ 48*(n:ℝ)^4*(p n:ℝ)^7) ∧
      (∀ e, |((Pinwheel.copiesOver G e).card : ℝ)-2*(n:ℝ)^7*(p n:ℝ)^15| ≤
        (n:ℝ)^(-ε/6)*(2*(n:ℝ)^7*(p n:ℝ)^15)) ∧
      (∀ t, ∑ e, (∑ ψ ∈ Pinwheel.copiesOver G e, if Pinwheel.weight ψ t = 0 then (0:ℝ) else 1)
        ≤ 50*(n:ℝ)^6*(p n:ℝ)^13)) := by
  have hpb : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-1/(2:ℝ)+3/25) ≤ (p n:ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hp] with n hn hn'
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)).trans hn'
  have hbr := law Bowtie.pattern bowtieRoots 2 (3/25) (by norm_num) bowtie_density_root
    (by norm_num) (by norm_num) p hpb
  have hbf := WithHighProbability.forall_finite (ι := Fin 4) (p := p) (fun i =>
    law Bowtie.pattern (bowtieFace i) 2 (3/25) (by norm_num) (bowtie_density_face i)
      (by norm_num) (by norm_num) p hpb)
  have hpw : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-1/(11/4:ℝ)+ε) ≤ (p n:ℝ) := by
    norm_num at *
    exact hp
  have hwr := law Wheel.pattern Wheel.root (11/4) ε (by norm_num) wheel_density_root hε hε' p hpw
  have hwf := WithHighProbability.forall_finite (ι := Fin 8) (p := p) (fun i =>
    law Wheel.pattern (Wheel.face i) (11/4) ε (by norm_num) (wheel_density_face i) hε hε' p hpw)
  apply (hbr.and (hbf.and (hwr.and hwf))).mono
  have hsmall := eventually_const_mul_decay_le 24 (a := ε/6) (b := 0) (by positivity)
  have hsb := eventually_const_mul_decay_le 2 (a := (3/25)/6) (b := 0) (by norm_num)
  filter_upwards [hsmall,hsb] with n hn hnb
  intro G h
  obtain ⟨br,bf,wr,wf⟩ := h
  simp only [neg_zero,Real.rpow_zero,← neg_div] at hn hnb
  have hpn : 0 ≤ (p n : ℝ) := (p n).property.1
  refine ⟨?_,?_,?_,?_⟩
  · intro u v huv
    have hx := (abs_le.mp (bowtie_root_typical br u v huv)).1
    simp only [Fintype.card_fin, ← neg_div] at hx
    nlinarith [mul_nonneg (show 0 ≤ 1/2 - (n:ℝ)^(-((3/25)/6):ℝ) by linarith)
      (by positivity : 0 ≤ (n:ℝ)^5*(p n:ℝ)^10)]
  · intro t
    exact bowtieSupport_le t (by simp) hpn (by rw [←neg_div]; linarith) bf
  · intro e
    simpa only [Fintype.card_fin] using wheel_root_typical wr e
  · intro t
    exact wheelSupport_le t (by simp) hpn (by linarith) wf

end
end FractionalTriangleDecomposition
