import FractionalTriangleDecomposition.ConcentrationFamilies

namespace FractionalTriangleDecomposition.Rooted

open MeasureTheory Finset Filter Real
open scoped Classical Topology unitInterval
noncomputable section
variable {U : Type} [Fintype U]

set_option maxHeartbeats 400000 in
/-- Uniform in the root map and in the chosen subfamily. The exponent
ε/5 leaves room for the finite-vertex correction to the mean. -/
theorem family_tail (hKV : KimVu) (H : SimpleGraph U) (S : Finset U) {α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hd : Density H S α) :
    let k := max (rootedEdges H S).card 1
    ∀ᶠ n : ℕ in atTop, ∀ φ : S ↪ Fin n, ∀ C : Finset (Candidate φ), ∀ p : I,
      (n:ℝ)^(-1/α+ε) ≤ (p:ℝ) →
      (SimpleGraph.binomialRandom (Fin n) p).real
        {G | (n:ℝ)^(-ε/5)*scale H S n p < |(familyCount H φ C G:ℝ) - familyMean H C p|} ≤
        2*exp 2 * ((Fintype.card (Sym2 (Fin n)):ℝ)+1)^k * exp (-(n:ℝ)^(ε/(12*k))) := by
  let k := max (rootedEdges H S).card 1
  let B : ℝ := ((Fintype.card U+1 : ℕ):ℝ)^Fintype.card U
  have hk : 1 ≤ k := le_max_right ..
  have hk₀ : 0 < (k:ℝ) := by exact_mod_cast hk
  have grows (δ : ℝ) (hδ : 0 < δ) (b : ℝ) : ∀ᶠ n : ℕ in atTop, b ≤ (n:ℝ)^δ :=
    ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop b
  filter_upwards [eventually_ge_atTop 1, grows (ε/3) (by positivity) B,
    grows (ε/20) (by positivity) (kimVuCoefficient k)] with n hn hB hK
  intro φ C p hp
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  let M := scale H S n p
  have hp₀ := p.2.1
  have hM : 0 ≤ M := by dsimp [M, scale]; positivity
  let ρ := (n:ℝ)^(-ε/3)
  let lambda := (n:ℝ)^(ε/(12*k))
  have hρ : 0 ≤ ρ := rpow_nonneg hn₀.le _
  have hρ' : ρ ≤ 1 := by
    simpa [ρ] using rpow_le_rpow_of_exponent_le hn' (show -ε/3 ≤ 0 by linarith)
  have hlambda : 1 ≤ lambda := one_le_rpow hn' (by positivity)
  let J := Sym2 (Fin n)
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let E := fun i : C => imageEdges H φ i.val
  have hmean : ∑ i : C, (1:ℝ) * (p:ℝ)^(E i).card = familyMean H C p := by
    simp [E, imageEdges, familyMean]
  have hderiv (A : Finset J) (hA : A.Nonempty) (_ : A.card ≤ k) :
      (∑ i : C, if A ⊆ E i then (1:ℝ)*(p:ℝ)^((E i).card-A.card) else 0) ≤ ρ^2*M := by
    calc
      _ ≤ derivativeMean H φ p A := by
        have hr := derivativeMean_eq H φ (p:ℝ) A
        apply le_trans _ hr.symm.le
        simp only [one_mul, E, imageEdges, card_map]
        rw [sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp₀ _)
        apply Nat.cast_le.mpr
        apply card_le_card_of_injOn Subtype.val
        · intro i hi
          simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hi
          let _ : DecidableEq (Fin n) := Classical.decEq _
          exact mem_filter.mpr ⟨mem_univ _, hi⟩
        · exact Subtype.val_injective.injOn
      _ ≤ B*(n:ℝ)^(-ε)*M := derivative_relative hα hε.le hd hn φ hp A hA
      _ ≤ (n:ℝ)^(ε/3)*(n:ℝ)^(-ε)*M := by gcongr
      _ = _ := by
        dsimp [ρ]
        rw [← rpow_add hn₀, ← rpow_two, ← rpow_mul hn₀.le]
        congr 2
        ring
  have h := hKV μ SimpleGraph.edgeSet (Sym2.diagSetᶜ : Set J) p (fun A hA => by
    constructor
    · exact (Set.toFinite _).measurableSet
    · rw [measureReal_def, probability_all_edges p _ (fun e he => hA he)]
      simp) E (fun _ => 1) k hk (fun i => ⟨fun _ he => imageEdges_nondiag H φ _ _ he,
        by simp [E, imageEdges, k], zero_le_one⟩)
    M ρ lambda hM hρ hρ' hlambda (hmean ▸ familyMean_le_scale H C p.2.1) hderiv
  apply le_trans (measureReal_mono (μ := μ) ?_) h
  intro G he
  rw [hmean]
  have hcount : (∑ i : C, if (E i : Set J) ⊆ G.edgeSet then (1:ℝ) else 0) =
      familyCount H φ C G := by
    simp only [E]
    rw [Finset.sum_coe_sort C (fun c => if (imageEdges H φ c : Set _) ⊆ G.edgeSet then (1:ℝ) else 0)]
    simp [familyCount]
  simp only [Set.mem_ofPred_eq] at *
  rw [hcount]
  apply lt_of_le_of_lt _ he
  have hlambdak : lambda^k = (n:ℝ)^(ε/12) := by
    dsimp [lambda]
    rw [← rpow_natCast, ← rpow_mul hn₀.le]
    congr 1
    field_simp
  rw [hlambdak]
  calc
    _ ≤ (n:ℝ)^(ε/20)*M*ρ*(n:ℝ)^(ε/12) := by gcongr
    _ = (n:ℝ)^(-ε/5)*M := by
      rw [show (n:ℝ)^(ε/20)*M*ρ*(n:ℝ)^(ε/12) =
        ((n:ℝ)^(ε/20)*(n:ℝ)^(-ε/3)*(n:ℝ)^(ε/12))*M by ring,
        ← rpow_add hn₀, ← rpow_add hn₀]
      congr 2
      ring

end
end FractionalTriangleDecomposition.Rooted
