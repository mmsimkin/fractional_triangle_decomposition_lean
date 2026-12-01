import FractionalTriangleDecomposition.LayersCounting

/-! # Fixed-source estimates for the nonexceptional layers

When the source avoids `u,v`, its counts have a common main term by Claim 5.11
or 5.15. Centering these counts at each tail costs at most twice the total
error against this main term. Edges involving a reserved vertex are accounted
for separately, as in (6.18).
-/

namespace FractionalTriangleDecomposition.Pinwheel.WheelFamily
open Finset
open scoped Classical
noncomputable section

universe u
variable {V P : Type u} {I : Type*} [Fintype V] {G : SimpleGraph V}

/-- Centering a finite row at its own mean costs at most twice the error
against any constant reference. -/
theorem sum_abs_sub_mean_le (t : Finset I) (f : I → ℝ) (r : ℝ) :
    ∑ i ∈ t, |f i - (∑ j ∈ t, f j) / t.card| ≤ 2 * ∑ i ∈ t, |f i - r| := by
  by_cases ht : t.Nonempty
  · have hpos : 0 < (t.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ht
    let m := (∑ j ∈ t, f j) / t.card
    have hmean : (t.card : ℝ) * |r-m| ≤ ∑ i ∈ t, |f i - r| := by
      rw [← abs_of_pos hpos, ← abs_mul, mul_sub, show (t.card : ℝ)*m = ∑ i ∈ t, f i by dsimp [m]; field_simp]
      rw [abs_sub_comm, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    have hbound (i : I) : |f i-m| ≤ |f i-r| + |r-m| := by
      simpa using abs_sub_le (f i) r m
    calc
      _ ≤ ∑ i ∈ t, (|f i-r| + |r-m|) := Finset.sum_le_sum fun i _ => hbound i
      _ ≤ _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; linarith
  · simp [Finset.not_nonempty_iff_eq_empty.mp ht]

omit [Fintype V] in
theorem sourceCount_eq_zero_of_not_adj (s : WheelFamily G P) (flip : Bool) {u x : V}
    (h : ¬ G.Adj u x) : s.sourceCount flip (u,x) = 0 := by
  unfold sourceCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hh := (Finset.mem_filter.mp hp).2
  apply h
  rw [← show (s.ends flip p).fst = u from congrArg Prod.fst hh,
    ← show (s.ends flip p).snd = x from congrArg Prod.snd hh]
  exact (s.ends flip p).adj

theorem countDeviation_le_reference (s : WheelFamily G P) (flip : Bool) (r : V → ℝ) :
    s.countDeviation flip ≤
      2 * ∑ u : V, ∑ x ∈ G.neighborFinset u, |(s.sourceCount flip (u,x) : ℝ) - r u| := by
  unfold countDeviation
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset u))]
  · calc
      _ = ∑ x ∈ G.neighborFinset u, |(s.sourceCount flip (u,x) : ℝ) - s.neighborMean flip u| := by
        apply Finset.sum_congr rfl
        intro x hx
        simp [expectedOnStar, show G.Adj u x by simpa using hx]
      _ ≤ _ := by
        simpa [neighborMean] using sum_abs_sub_mean_le
          (G.neighborFinset u) (fun x => (s.sourceCount flip (u,x) : ℝ)) (r u)
  · intro x _ hx
    have h : ¬G.Adj u x := by simpa using hx
    simp [expectedOnStar, h, s.sourceCount_eq_zero_of_not_adj flip h]

/-- The fixed-source estimate for a disjoint branch. `R` is the set of
reserved vertices (in the paper, the receiving edge's endpoints).
The second term counts the oriented neighbor pairs touching a reserved head. -/
theorem countDeviation_disjoint (s : WheelFamily G P) (flip : Bool) (R : Finset V)
    {M η : ℝ} (hη : 0 ≤ η)
    (hfree : ∀ u ∉ R, ∀ x ∉ R, G.Adj u x → |(s.sourceCount flip (u,x) : ℝ) - M| ≤ η)
    (hexcl : ∀ u x, u ∈ R ∨ x ∈ R → s.sourceCount flip (u,x) = 0) :
    s.countDeviation flip ≤ 2 * ((∑ u : V, (G.degree u : ℝ)) * η +
      (∑ u : V, ((G.neighborFinset u ∩ R).card : ℝ)) * |M|) := by
  let ref := fun u => if u ∈ R then 0 else M
  apply (s.countDeviation_le_reference flip ref).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u _
  calc
    _ ≤ ∑ x ∈ G.neighborFinset u, (η + if x ∈ R then |M| else 0) := by
      apply Finset.sum_le_sum
      intro x hx
      by_cases hu : u ∈ R
      · simp [ref, hu, hexcl u x (Or.inl hu)]
        split <;> positivity
      · simp only [ref, if_neg hu]
        by_cases hR : x ∈ R
        · simp [hR, hexcl u x (Or.inr hR), hη]
        · simpa [hR] using hfree u hu x hR (by simpa using hx)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      have hs : (G.neighborFinset u).filter (fun x => x ∈ R) = G.neighborFinset u ∩ R := by ext; simp
      simp [hs]

theorem sum_sourceCount_neighbors (s : WheelFamily G P) (flip : Bool) :
    (∑ u : V, ∑ x ∈ G.neighborFinset u, (s.sourceCount flip (u,x) : ℝ)) = s.paths.card := by
  have h := s.unweighted_sum_source (fun _ => 1) flip
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Fintype.sum_prod_type] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_subset (Finset.subset_univ (G.neighborFinset u))]
  · apply Finset.sum_congr rfl
    intro x _
    by_cases hh : G.Adj u x <;> simp [discrepancyAt,hh,s.sourceCount_eq_zero_of_not_adj]
  · intro x _ hx
    simp [s.sourceCount_eq_zero_of_not_adj flip (show ¬G.Adj u x by simpa using hx)]

/-- A uniformly populated row with a small forbidden subset has small
relative error compared with the total number of embeddings in that row. -/
theorem row_forbidden_relative (S R : Finset I) [DecidableEq I] (f : I → ℝ) {M η : ℝ}
    (hM : 0 ≤ M) (hη : 0 ≤ η) (hsmall : η ≤ 1/4)
    (hban : ((S ∩ R).card : ℝ) ≤ η * S.card)
    (hgood : ∀ x ∈ S, x ∉ R → |f x - M| ≤ η*M)
    (hbad : ∀ x ∈ S, x ∈ R → f x = 0) :
    ∑ x ∈ S, |f x - M| ≤ 4*η*(∑ x ∈ S, f x) := by
  let err := ∑ x ∈ S, |f x-M|
  have hub : err ≤ 2*η*((S.card:ℝ)*M) := by
    calc
      err ≤ ∑ x ∈ S, (η*M + if x ∈ R then M else 0) := by
        apply Finset.sum_le_sum
        intro x hx
        by_cases hr : x ∈ R
        · simp [hr,hbad x hx hr,abs_of_nonneg hM,mul_nonneg hη hM]
        · simpa [hr] using hgood x hx hr
      _ = (S.card:ℝ)*(η*M) + (S∩R).card*M := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        have hS : S.filter (fun x => x ∈ R) = S∩R := by ext; simp
        simp [hS]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hban hM]
  have hmain : (S.card:ℝ)*M ≤ (∑ x ∈ S, f x) + err := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    dsimp [err]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => by linarith [neg_abs_le (f x - M)]
  have hs : 2*η*((S.card:ℝ)*M) ≤ (1/2)*((S.card:ℝ)*M) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hMbound : (S.card:ℝ)*M ≤ 2 * ∑ x ∈ S, f x := by linarith
  exact hub.trans (by nlinarith only [mul_le_mul_of_nonneg_left hMbound hη])

theorem countDeviation_disjoint_relative (s : WheelFamily G P) (flip : Bool) (R : Finset V)
    {M η : ℝ} (hM : 0 ≤ M) (hη : 0 ≤ η) (hsmall : η ≤ 1/4)
    (hban : ∀ u, ((G.neighborFinset u ∩ R).card : ℝ) ≤ η * G.degree u)
    (hfree : ∀ u ∉ R, ∀ x ∉ R, G.Adj u x → |(s.sourceCount flip (u,x) : ℝ) - M| ≤ η*M)
    (hexcl : ∀ u x, u ∈ R ∨ x ∈ R → s.sourceCount flip (u,x) = 0) :
    s.countDeviation flip ≤ 8*η*s.paths.card := by
  let r := fun u => if u ∈ R then 0 else M
  apply (s.countDeviation_le_reference flip r).trans
  rw [← s.sum_sourceCount_neighbors flip, show (8:ℝ)*η = 2*(4*η) by ring, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  by_cases hu : u ∈ R
  · simp [r,hu,hexcl u _ (Or.inl hu)]
  · simp only [r,if_neg hu]
    apply row_forbidden_relative _ R _ hM hη hsmall (by simpa using hban u)
    · intro x hx hr; exact hfree u hu x hr (by simpa using hx)
    · intro x _ hr; simp [hexcl u x (Or.inr hr)]

end
end FractionalTriangleDecomposition.Pinwheel.WheelFamily
