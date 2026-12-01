import FractionalTriangleDecomposition.Bowtie
import FractionalTriangleDecomposition.Incidence
import FractionalTriangleDecomposition.EdgeAdjustment

/-! # Estimates for the initial weighting and the bowtie correction -/

namespace FractionalTriangleDecomposition

open scoped BigOperators Classical
noncomputable section

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Twice the weight at a vertex is the sum of the weights on the incident edges.
For a constant triangle weight, each summand is a codegree times this constant. -/
theorem vertexWeight_const_estimate {c d η : ℝ} (hc : 0 ≤ c)
    (hcodeg : ∀ u v, G.Adj u v →
      |(Fintype.card (G.commonNeighbors u v) : ℝ) - d| ≤ η * d) (u : V) :
    |2 * vertexWeight G u (fun _ => c) - G.degree u * (d * c)| ≤
      G.degree u * (η * d * c) := by
  have he (v : V) (hv : v ∈ G.neighborFinset u) :
      |pairWeight G (fun _ => c) u v - d * c| ≤ η * d * c := by
    have ha : G.Adj u v := by simpa using hv
    simpa [pairWeight, card_pairTriangles G ha, ← sub_mul, abs_mul, abs_of_nonneg hc] using
      (mul_le_mul_of_nonneg_right (hcodeg u v ha) hc)
  calc
    _ = |∑ v ∈ G.neighborFinset u, (pairWeight G (fun _ => c) u v - d*c)| := by
      simp [Finset.sum_sub_distrib, sum_pairWeight_neighbors]
    _ ≤ ∑ v ∈ G.neighborFinset u, |pairWeight G (fun _ => c) u v - d*c| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ G.neighborFinset u, η*d*c := Finset.sum_le_sum he
    _ = _ := by simp

/-- The two estimates used in (6.4) and just after (6.5).
Here `d = np²` and `η` is the relative codegree error. -/
theorem uniform_estimates (hT : Nonempty (Triangle G)) (hE : Nonempty (Edge G))
    {d η : ℝ} (hd : 0 < d) (hη : 0 ≤ η) (hsmall : η ≤ 1/2)
    (hcodeg : ∀ u v, G.Adj u v →
      |(Fintype.card (G.commonNeighbors u v) : ℝ) - d| ≤ η * d) :
    (∀ t, |uniformWeight G t - 1/d| ≤ 2*η/d) ∧
    (∀ u, |vertexDefect G (uniformWeight G) u| ≤ 2*η*G.degree u) := by
  let c : ℝ := (Fintype.card (Edge G) : ℝ) / (3 * Fintype.card (Triangle G))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hloc := vertexWeight_const_estimate G hc hcodeg
  let m : ℝ := 2 * Fintype.card (Edge G)
  have hm : 0 < m := by dsimp [m]; positivity
  have hdeg : (∑ u : V, (G.degree u : ℝ)) = m := by
    rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card]
    push_cast
    rfl
  have hmass : 2 * (∑ u, vertexWeight G u (fun _ => c)) = m := by
    rw [sum_vertexWeight]
    change 2 * (3 * ∑ t, uniformWeight G t) = _
    rw [sum_uniformWeight G hT]
    dsimp [m]
    ring
  have htotal : |m - m*(d*c)| ≤ m*(η*d*c) := calc
    _ = |∑ u : V, (2*vertexWeight G u (fun _ => c) - G.degree u*(d*c))| := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hdeg, hmass]
    _ ≤ ∑ u : V, |2*vertexWeight G u (fun _ => c) - G.degree u*(d*c)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u : V, G.degree u*(η*d*c) := Finset.sum_le_sum fun u _ => hloc u
    _ = _ := by rw [← Finset.sum_mul, hdeg]
  rw [show m - m*(d*c) = m*(1-d*c) by ring, abs_mul, abs_of_pos hm,
    mul_le_mul_iff_right₀ hm, mul_assoc] at htotal
  have hdc : d*c ≤ 2 := by
    nlinarith [neg_abs_le (1-d*c), mul_le_mul_of_nonneg_right hsmall
      (mul_nonneg hd.le hc)]
  have herr : |d*c-1| ≤ 2*η := by
    rw [abs_sub_comm]
    exact htotal.trans (by nlinarith [mul_le_mul_of_nonneg_left hdc hη])
  constructor
  · intro t
    change |c - 1/d| ≤ _
    apply (le_div_iff₀ hd).2
    calc
      |c-1/d| * d = |(c-1/d)*d| := by rw [abs_mul, abs_of_pos hd]
      _ = |d*c-1| := by congr 1; field_simp
      _ ≤ _ := herr
  · intro u
    have h₂ := mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg (G.degree u) (α := ℝ))
    have h₃ : η*d*c ≤ 2*η := by nlinarith [mul_le_mul_of_nonneg_left hdc hη]
    have h₄ := (hloc u).trans (mul_le_mul_of_nonneg_left h₃
      (Nat.cast_nonneg (G.degree u) (α := ℝ)))
    have ha := (abs_le.mp h₄)
    have hb := (abs_le.mp (show |(G.degree u : ℝ)*(d*c-1)| ≤ _ by
      simpa only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (G.degree u) (α := ℝ))] using h₂))
    change |vertexWeight G u (fun _ => c) - G.degree u / 2| ≤ _
    exact abs_le.mpr ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩

omit [Fintype V] in
theorem bowtieWeight_abs_le_one (b : Bowtie G) (t : Triangle G) : |bowtieWeight G b t| ≤ 1 := by
  have hd (i j : Fin 4) (h : bowtieFace i ≠ bowtieFace j) : b.face G i ≠ b.face G j := by
    intro he
    exact h (Finset.map_injective _ (congrArg Subtype.val he))
  have hpos := hd 0 1 (by decide)
  have hneg := hd 2 3 (by decide)
  simp only [bowtieWeight, triangleIndicator, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
  split_ifs <;> norm_num <;> grind

/-- Number of labelled bowties over a prescribed ordered pair acting on a triangle. -/
def bowtieSupport (u v : V) (t : Triangle G) : ℝ :=
  ∑ b ∈ bowtiesAt G u v, if bowtieWeight G b t = 0 then 0 else 1

theorem meanBowtie_abs_le (u v : V) (t : Triangle G) {B : ℝ} (hB : 0 < B)
    (hlower : u ≠ v → B ≤ ((bowtiesAt G u v).card : ℝ)) :
    |meanBowtie G u v t| ≤ bowtieSupport G u v t / B := by
  by_cases huv : u = v
  · subst v
    have he : bowtiesAt G u u = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro b hb
      obtain ⟨h₀,h₁⟩ := (Finset.mem_filter.mp hb).2
      have h := b.val.injective (h₀.trans h₁.symm)
      exact (by decide : (0 : Fin 7) ≠ 1) h
    simp [meanBowtie, bowtieSupport, he]
  · have h := EdgeAdjustment.sum_abs_average_le (E := Unit) (fun _ => bowtiesAt G u v)
      (bowtieWeight G) t B (bowtieSupport G u v t) hB (fun _ => hlower huv)
      (fun _ b _ => bowtieWeight_abs_le_one G b t) (by simp [bowtieSupport])
    simpa [meanBowtie, EdgeAdjustment.average, div_eq_inv_mul, Finset.sum_apply] using h

/-- Equation (6.5), before substituting the bounds from Claim 5.3. -/
theorem abs_corrected_sub_le (w : Triangle G → ℝ) (t : Triangle G) {B K D : ℝ}
    (hB : 0 < B) (hD : 0 ≤ D) (hlower : ∀ u v : V, u ≠ v → B ≤ ((bowtiesAt G u v).card : ℝ))
    (hcount : ∑ u : V, ∑ v : V, bowtieSupport G u v t ≤ K)
    (hdefect : ∀ u, |vertexDefect G w u| ≤ D) :
    |correctedWeight G w t - w t| ≤ (Fintype.card V : ℝ)⁻¹ * (D * (K / B)) := by
  simp only [correctedWeight, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, sub_sub_cancel_left, abs_neg, abs_mul, abs_inv, Nat.abs_cast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ u : V, |vertexDefect G w u * ∑ v : V, meanBowtie G u v t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u : V, D * ∑ v : V, bowtieSupport G u v t / B := by
      apply Finset.sum_le_sum
      intro u _
      rw [abs_mul]
      apply mul_le_mul (hdefect u) _ (abs_nonneg _) hD
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ =>
        meanBowtie_abs_le G u v t hB (hlower u v))
    _ ≤ _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_div]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcount hB.le) hD

/-- Finite form of Lemma 6.2. Substituting the degree, codegree and bowtie counts yields
relative error `2η + 288η` when `d = np²` and `η = n^(-1/10)`. -/
theorem initial_weighting (hT : Nonempty (Triangle G)) (hE : Nonempty (Edge G))
    {d η B K Δ : ℝ} (hd : 0 < d) (hη : 0 ≤ η) (hsmall : η ≤ 1/2)
    (hB : 0 < B) (hΔ : 0 ≤ Δ)
    (hcodeg : ∀ u v, G.Adj u v →
      |(Fintype.card (G.commonNeighbors u v) : ℝ) - d| ≤ η*d)
    (hdegree : ∀ u, (G.degree u : ℝ) ≤ Δ)
    (hlower : ∀ u v : V, u ≠ v → B ≤ ((bowtiesAt G u v).card : ℝ))
    (hcount : ∀ t, ∑ u : V, ∑ v : V, bowtieSupport G u v t ≤ K) :
    let w₀ := correctedWeight G (uniformWeight G)
    VertexBalanced G w₀ ∧ ∀ t, |w₀ t - 1/d| ≤ 2*η/d + (Fintype.card V : ℝ)⁻¹ * (2*η*Δ*(K/B)) := by
  obtain ⟨hweight, hdefect⟩ := uniform_estimates G hT hE hd hη hsmall hcodeg
  constructor
  · apply vertexBalanced_correctedUniform G hT
    intro u v huv
    apply Finset.card_pos.mp
    exact_mod_cast (hB.trans_le (hlower u v huv))
  · intro t
    have hcorr := abs_corrected_sub_le G (uniformWeight G) t hB
      (by positivity : 0 ≤ 2*η*Δ) hlower (hcount t)
      (fun u => (hdefect u).trans (mul_le_mul_of_nonneg_left (hdegree u) (by positivity)))
    exact (abs_sub_le _ (uniformWeight G t) _).trans (by linarith [hweight t, hcorr])

end
end FractionalTriangleDecomposition
