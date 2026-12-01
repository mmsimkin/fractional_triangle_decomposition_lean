import FractionalTriangleDecomposition.Main
import FractionalTriangleDecomposition.WheelAvoidance
import FractionalTriangleDecomposition.NeighborhoodConcentration
import FractionalTriangleDecomposition.FanCostBound

/-! # Graph estimates at the scales of the construction in Section 6 -/

namespace FractionalTriangleDecomposition

open Filter Finset Real
open scoped Classical unitInterval
noncomputable section

/-- Degrees are large enough to absorb all the fixed forbidden labels on a star. -/
theorem construction_neighborhoods {ε : ℝ} (hε : 0 < ε) (p : ℕ → I)
    (hp : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-(4/11:ℝ)+ε) ≤ (p n:ℝ)) :
    WithHighProbability p (fun n G =>
      (∀ u, (G.degree u:ℝ) ≤ 3/2*n*(p n:ℝ)) ∧
      (∀ u, 24 ≤ (n:ℝ)^(-ε/7)*G.degree u) ∧
      (∀ u v, G.Adj u v → |(Fintype.card (G.commonNeighbors u v):ℝ) - n*(p n:ℝ)^2| ≤
        (n:ℝ)^(-(1:ℝ)/10)*(n*(p n:ℝ)^2)) ∧
      (∀ a : G.Dart, ((Pinwheel.initialFan a).paths.card:ℝ) ≤ 2*(n*(p n:ℝ)^2))) := by
  have hp₀ : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-(4/11:ℝ)) ≤ (p n:ℝ) := by
    filter_upwards [hp,eventually_ge_atTop (1:ℕ)] with n h hn
    exact (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)).trans h
  apply (Neighborhood.degree_codegree_whp p hp₀).mono
  have hg := ((tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 48
  have hdeg := eventually_const_mul_decay_le 2 (a := 1/5) (b := 0) (by norm_num)
  filter_upwards [hp,hg,hdeg,eventually_ge_atTop (1:ℕ)] with n hp' hn' hsmall hn
  intro G hG
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hpₙ := (p n).2.1
  have hnp : 0 ≤ n*(p n:ℝ) := mul_nonneg hn₀.le hpₙ
  have hη : (n:ℝ)^(-(1:ℝ)/5) ≤ 1/2 := by
    simp only [neg_zero, rpow_zero, ←neg_div] at hsmall
    linarith
  have hδ : (n:ℝ)^(-(1:ℝ)/10) ≤ 1 := by
    simpa using rpow_le_rpow_of_exponent_le hn₁ (show -(1:ℝ)/10 ≤ 0 by norm_num)
  have hlarge : 48 ≤ (n:ℝ)^(-ε/7)*(n*(p n:ℝ)) := by
    calc
      _ ≤ (n:ℝ)^(1/2:ℝ) := hn'
      _ ≤ (n:ℝ)^((-ε/7) + (1 + (-(4/11:ℝ)+ε))) := rpow_le_rpow_of_exponent_le hn₁ (by linarith)
      _ = (n:ℝ)^(-ε/7)*(n*(n:ℝ)^(-(4/11:ℝ)+ε)) := by rw [rpow_add hn₀,rpow_add hn₀,rpow_one]
      _ ≤ _ := by gcongr
  have hτ := rpow_nonneg hn₀.le (-ε/7)
  refine ⟨?_,?_,fun u v h => hG.2 u v h.ne,?_⟩
  · intro u
    linarith only [(abs_le.mp (hG.1 u)).2, mul_le_mul_of_nonneg_right hη hnp]
  · intro u
    have hlow : n*(p n:ℝ) ≤ 2*G.degree u := by
      linarith only [(abs_le.mp (hG.1 u)).1, mul_le_mul_of_nonneg_right hη hnp]
    linarith only [hlarge,mul_le_mul_of_nonneg_left hlow hτ]
  · intro a
    change (((univ : Finset (G.commonNeighbors a.fst a.snd)).card:ℕ):ℝ) ≤ _
    rw [Finset.card_univ]
    linarith only [(abs_le.mp (hG.2 _ _ a.fst_ne_snd)).2,
      mul_le_mul_of_nonneg_right hδ (mul_nonneg hn₀.le (sq_nonneg (p n:ℝ)))]

namespace Pinwheel

/-- A collision in an oriented copy is also a collision among unrestricted
copies rooted at its underlying edge. -/
theorem wheelsThrough_bound {V : Type*} [Fintype V] {G : SimpleGraph V} {p ε τ m : ℝ}
    (ht : Rooted.Typical Wheel.pattern Wheel.root G p ε) (hτ : 0 ≤ τ)
    (hscale : (Fintype.card V:ℝ)^(-ε/7) ≤ τ)
    (hcnt : ∀ e : Edge G, ((copiesOver G e).card:ℝ) ≤ 2*m)
    (a : G.Dart) (x : V) (hx : x ∉ ({a.fst,a.snd}:Finset V)) :
    ((wheelsThrough a x).card:ℝ) ≤ 2*τ*m := by
  apply orientedThrough_le hτ hcnt _ a x hx
  intro e y hy
  exact (avoidance_of_typical ht e y hy).trans
    (mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg _))

end Pinwheel
end
end FractionalTriangleDecomposition
