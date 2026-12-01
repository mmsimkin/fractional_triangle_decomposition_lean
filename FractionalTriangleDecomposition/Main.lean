import FractionalTriangleDecomposition.InitialEstimates
import FractionalTriangleDecomposition.RandomGraph
import FractionalTriangleDecomposition.OneWheelCancellation
import FractionalTriangleDecomposition.LayersCounting

/-! # Constructing the fractional triangle decomposition

This file assembles the uniform, bowtie and pinwheel stages on a fixed graph.
TheoremOneOne.lean proves that their graph-count hypotheses hold with high probability.
-/

namespace FractionalTriangleDecomposition

open Filter Topology
open scoped Classical unitInterval
noncomputable section

/-- The counts used in the three stages, including the errors of the terminal
source counts and the weights of colliding wheel extensions in Claim 6.3. -/
structure ConstructionEstimates {n : ℕ} (G : SimpleGraph (Fin n)) (p ε C : ℝ) : Prop where
  degree : ∀ u, (G.degree u : ℝ) ≤ 3/2 * n*p
  codegree : ∀ u v, G.Adj u v →
    |(Fintype.card (G.commonNeighbors u v) : ℝ) - n*p^2| ≤ (n:ℝ)^(-(1:ℝ)/10)*(n*p^2)
  bowties : ∀ u v, u ≠ v → (n:ℝ)^5*p^10/2 ≤ ((bowtiesAt G u v).card : ℝ)
  bowtieSupportCount : ∀ t, ∑ u, ∑ v, bowtieSupport G u v t ≤ 48*(n:ℝ)^4*p^7
  oneWheel : Pinwheel.OneWheelCounts G (2*(n:ℝ)^7*p^15) (n*p^2) ((n:ℝ)^(-ε/6))
  wheelSupportCount : ∀ t, ∑ e, (∑ ψ ∈ Pinwheel.copiesOver G e,
    if Pinwheel.weight ψ t = 0 then (0:ℝ) else 1) ≤ 50*(n:ℝ)^6*p^13
  fanCount : ∀ a : G.Dart, Pinwheel.fanCountCost (2*(n:ℝ)^7*p^15) a ≤ C*(n*p^2)*(n:ℝ)^(-ε/7)

/-- At the theorem's density, the reciprocal codegree scale is small enough for
the excluded vertices in a wheel prefix. -/
theorem inv_codegree_scale {n p ε : ℝ} (hn : 1 ≤ n) (hε : 0 ≤ ε)
    (hp : n^(-(4/11:ℝ)+ε) ≤ p) : 1/(n*p^2) ≤ n^(-ε/7) := by
  have hn₀ : 0 < n := by linarith
  have hp₀ := (Real.rpow_pos_of_pos hn₀ _).trans_le hp
  apply (div_le_iff₀ (mul_pos hn₀ (sq_pos_of_pos hp₀))).2
  calc
    1 = n^(0:ℝ) := (Real.rpow_zero _).symm
    _ ≤ n^(-ε/7 + (1 + 2*(-(4/11:ℝ)+ε))) :=
      Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    _ = n^(-ε/7)*(n*(n^(-(4/11:ℝ)+ε))^2) := by
      rw [Real.rpow_add hn₀, Real.rpow_add hn₀, Real.rpow_one, mul_comm 2,
        Real.rpow_mul hn₀.le, Real.rpow_two]
    _ ≤ _ := by gcongr

/-- On every graph satisfying the estimates, for sufficiently large order,
the paper's explicit weight sequence converges to a fractional decomposition. -/
theorem eventually_construct_ftd {ε C : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) (hC : 133 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : ℝ) (G : SimpleGraph (Fin n)), (n:ℝ)^(-(4/11:ℝ)+ε) ≤ p →
      ConstructionEstimates G p ε C →
      ∃ φ, (∀ x, Tendsto (fun t => wheelIterates G (correctedWeight G (uniformWeight G)) t x)
        atTop (𝓝 (φ x))) ∧ IsFractionalTriangleDecomposition G φ := by
  have hscale := eventually_iteration_scales hε C
  have hη := eventually_const_mul_decay_le 2 (a := 1/10) (b := 0) (by norm_num)
  have hstart := eventually_const_mul_decay_le 290 (a := 1/10) (b := ε/6) (by linarith)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hscale, hη, hstart] with n hn hs hsmall herr
  intro p G hdensity h
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hp := (Real.rpow_pos_of_pos hn' _).trans_le hdensity
  let η : ℝ := (n:ℝ)^(-(1:ℝ)/10)
  have hη₀ : 0 ≤ η := Real.rpow_nonneg hn'.le _
  have hhalf : η ≤ 1/2 := by
    simp only [neg_zero, Real.rpow_zero, ← neg_div] at hsmall
    dsimp [η]
    linarith
  have hB : 0 < (n:ℝ)^5*p^10/2 := by positivity
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have huv : u ≠ v := by intro e; have := congrArg Fin.val e; simp [u,v] at this
  have hpos := hB.trans_le (h.bowties u v huv)
  obtain ⟨b, _⟩ := Finset.card_pos.mp (by exact_mod_cast hpos : 0 < (bowtiesAt G u v).card)
  have hT : Nonempty (Triangle G) := ⟨b.face G 0⟩
  obtain ⟨x,y,_,hxy,_,_,_⟩ := SimpleGraph.is3Clique_iff.mp (b.face G 0).property
  have hE : Nonempty (Edge G) := ⟨⟨s(x,y), hxy⟩⟩
  have hd : 0 < n*p^2 := mul_pos hn' (sq_pos_of_pos hp)
  obtain ⟨hbal, hinit⟩ := initial_weighting G hT hE hd hη₀ hhalf hB
    (by positivity : 0 ≤ 3/2*(n:ℝ)*p) h.codegree h.degree h.bowties h.bowtieSupportCount
  have hm : 0 < 2*(n:ℝ)^7*p^15 := by positivity
  have herr₀ := Real.rpow_nonneg hn'.le (-ε/6)
  have hcopies (e : Edge G) : (n:ℝ)^7*p^15 ≤ ((Pinwheel.copiesOver G e).card : ℝ) := by
    have ht := (abs_le.mp (h.oneWheel.roots e)).1
    have hh := mul_le_mul_of_nonneg_right hs.initial hm.le
    linarith
  have hcancel : WheelCancellation G (n*p^2) ((n:ℝ)^(-ε/7)) C := by
    refine ⟨fun w D L _ => ?_, ?_⟩
    · apply edgeCancellation_of_oneWheelCounts hm hd herr₀ hs.initial
          (inv_codegree_scale hs.one_le hε.le hdensity) _ hC h.oneWheel
      exact Real.rpow_le_rpow_of_exponent_le hs.one_le (by linarith)
    · intro w D hw hD he a
      have hne (e : Edge G) : (Pinwheel.copiesOver G e).Nonempty :=
        Finset.card_pos.mp (Nat.cast_pos.mp (show (0 : ℝ) < _ from
          lt_of_lt_of_le (by positivity) (hcopies e)))
      exact (Pinwheel.fanError_three_le _ w hw hD hne he a).trans
        (mul_le_mul_of_nonneg_right (h.fanCount a) hD)
  apply ftd_of_wheel_cancellation G hp hε hε' (by linarith : 0 ≤ C) hs _ hbal _ h.codegree hcopies
    h.wheelSupportCount hcancel
  intro t
  apply (hinit t).trans
  rw [Fintype.card_fin]
  calc
    _ = 290*η/(n*p^2) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by simpa only [η, neg_div] using herr) hd.le

/-- Transfer the deterministic construction to the independent-edge graph law. -/
theorem theoremOneOne_of_construction_estimates
    (htyp : ∀ (ε : ℝ), 0 < ε → ε ≤ 1/2 → ∀ (p : ℕ → I),
      (∀ᶠ n : ℕ in atTop, (n:ℝ)^(-(4/11:ℝ)+ε) ≤ (p n : ℝ)) →
      ∃ C : ℝ, 133 ≤ C ∧ WithHighProbability p
        (fun n G => ConstructionEstimates G (p n) ε C)) :
    TheoremOneOne := by
  intro ε hε p hp
  let δ := min ε (1/2)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδ' : δ ≤ 1/2 := min_le_right _ _
  have hden : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-(4/11:ℝ)+δ) ≤ (p n : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hp] with n hn h
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
      (by dsimp [δ]; linarith [min_le_left ε (1/2:ℝ)])).trans h
  obtain ⟨C,hC,hprob⟩ := htyp δ hδ hδ' p hden
  apply hprob.mono
  filter_upwards [eventually_construct_ftd hδ hδ' hC, hden] with n hG hp'
  intro G h
  obtain ⟨φ, _, hφ⟩ := hG _ G hp' h
  exact ⟨φ, hφ⟩

end
end FractionalTriangleDecomposition
