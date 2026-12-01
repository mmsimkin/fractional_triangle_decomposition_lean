import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Iterating the edge adjustment

Section 6.4 of Mahabaduge and Simkin, *On fractional triangle decompositions of
random graphs*, arXiv:2511.15877v2. Here `support e` consists of the triangles
containing `e`, and `d` stands for `np²`. This part of the argument only uses
finite sums over the incidence sets.
-/

namespace FractionalTriangleDecomposition

open Filter Topology

variable {E T : Type*}

/-- Equation (6.6), written using the triangles incident with an edge. -/
def edgeError (support : E → Finset T) (w : T → ℝ) (e : E) : ℝ :=
  ∑ x ∈ support e, w x - 1

/-- Claim 6.4. The increment bound and the edge-discrepancy bound of Claim 6.3
give a pointwise limit. Summing the increment bound ensures its nonnegativity. -/
theorem exists_limit_ftd (support : E → Finset T) (w : ℕ → T → ℝ)
    (increment error : ℝ)
    (hstep : ∀ t x, |w t x - w (t + 1) x| ≤ increment * (1 / 2 : ℝ) ^ t)
    (herror : ∀ t e, |edgeError support (w t) e| ≤ error * (1 / 2 : ℝ) ^ t)
    (hbudget : ∀ x, 2 * increment ≤ w 0 x) :
    ∃ φ : T → ℝ, (∀ x, Tendsto (fun t => w t x) atTop (𝓝 (φ x))) ∧
      (∀ x, 0 ≤ φ x) ∧ ∀ e, ∑ x ∈ support e, φ x = 1 := by
  have hdist (x : T) (t : ℕ) :
      dist (w t x) (w (t + 1) x) ≤ increment * (1 / 2 : ℝ) ^ t := by
    simpa only [Real.dist_eq] using hstep t x
  have hcauchy (x : T) : CauchySeq (fun t => w t x) :=
    cauchySeq_of_le_geometric _ _ (by norm_num) (hdist x)
  choose φ hφ using fun x => cauchySeq_tendsto_of_complete (hcauchy x)
  refine ⟨φ, hφ, ?_, ?_⟩
  · intro x
    have h := dist_le_of_le_geometric_of_tendsto₀ _ _ (by norm_num) (hdist x) (hφ x)
    rw [Real.dist_eq] at h
    norm_num at h
    linarith [le_abs_self (w 0 x - φ x), hbudget x]
  · intro e
    have hlim : Tendsto (fun t => edgeError support (w t) e) atTop
        (𝓝 (edgeError support φ e)) :=
      (tendsto_finsetSum _ (fun x _ => hφ x)).sub tendsto_const_nhds
    have hzero : Tendsto (fun t => error * (1 / 2 : ℝ) ^ t) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
        (by norm_num)).const_mul error
    have he := le_of_tendsto_of_tendsto' hlim.abs hzero (fun t => herror t e)
    have hz := abs_eq_zero.mp (le_antisymm he (abs_nonneg _))
    exact sub_eq_zero.mp hz

/-- The constants in Claim 6.4: the initial weight is at least `1/(2d)`,
and the summed corrections cost at most `100 * error / d`. -/
theorem exists_limit_ftd_of_claim63 (support : E → Finset T) (w : ℕ → T → ℝ)
    {d error : ℝ} (hd : 0 < d) (hsmall : error ≤ 1 / 200)
    (D : ℕ → ℝ) (hbound : ∀ t, D t ≤ error * (1 / 2 : ℝ) ^ t)
    (hstep : ∀ t x, |w t x - w (t + 1) x| ≤ 50 / d * D t)
    (herror : ∀ t e, |edgeError support (w t) e| ≤ D t)
    (hinitial : ∀ x, 1 / (2 * d) ≤ w 0 x) :
    ∃ φ : T → ℝ, (∀ x, Tendsto (fun t => w t x) atTop (𝓝 (φ x))) ∧
      (∀ x, 0 ≤ φ x) ∧ ∀ e, ∑ x ∈ support e, φ x = 1 := by
  apply exists_limit_ftd support w (50 / d * error) error
  · intro t x
    simpa only [mul_assoc] using
      (hstep t x).trans (mul_le_mul_of_nonneg_left (hbound t) (by positivity))
  · intro t e
    exact (herror t e).trans (hbound t)
  · intro x
    apply le_trans _ (hinitial x)
    field_simp [hd]
    linarith

/-- An edge has approximately unit load whenever both its codegree and the
weights of its incident triangles approximate their common scales. -/
theorem edgeError_initial_le (support : E → Finset T) (w : T → ℝ)
    {d η κ : ℝ} (hd : 0 < d) (hη : 0 ≤ η)
    (hweight : ∀ x, |w x - 1 / d| ≤ η / d)
    (hcodeg : ∀ e, |((support e).card : ℝ) - d| ≤ κ * d) (e : E) :
    |edgeError support w e| ≤ (1 + κ) * η + κ := by
  have hdiv : |((support e).card : ℝ) / d - 1| ≤ κ := by
    rw [← div_self hd.ne' (a := d), ← sub_div, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    exact hcodeg e
  have hcard : ((support e).card : ℝ) / d ≤ 1 + κ := by
    linarith [(abs_le.mp hdiv).2]
  have h := (Finset.abs_sum_le_sum_abs (fun x => w x - 1 / d) (support e)).trans
    (Finset.sum_le_sum (fun x _ => hweight x))
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h
  unfold edgeError
  calc
    |∑ x ∈ support e, w x - 1| =
        |((∑ x ∈ support e, w x) - (support e).card * (1 / d)) +
          ((support e).card / d - 1)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ (support e).card * (η / d) + κ := add_le_add h hdiv
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_right hcard hη
      simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using add_le_add_left this κ

/-- A crude one-step estimate for the base cases of Claim 6.3. The codegree
bound and part (1) allow the maximum discrepancy to grow by at most 101. -/
theorem edgeError_succ_le (support : E → Finset T) (w w' : T → ℝ)
    {d b : ℝ} (hd : 0 < d) (hb : 0 ≤ b) (hcard : ∀ e, ((support e).card : ℝ) ≤ 2 * d)
    (herr : ∀ e, |edgeError support w e| ≤ b)
    (hmove : ∀ x, |w' x - w x| ≤ 50 / d * b) (e : E) :
    |edgeError support w' e| ≤ 101 * b := by
  have h := (Finset.abs_sum_le_sum_abs (fun x => w' x - w x) (support e)).trans
    (Finset.sum_le_sum (fun x _ => hmove x))
  have heq : edgeError support w' e =
      edgeError support w e + ∑ x ∈ support e, (w' x - w x) := by
    simp only [edgeError, Finset.sum_sub_distrib]
    ring
  calc
    |edgeError support w' e| ≤ |edgeError support w e| +
        |∑ x ∈ support e, (w' x - w x)| := heq ▸ abs_add_le _ _
    _ ≤ b + ((support e).card : ℝ) * (50 / d * b) := by
      simpa using add_le_add (herr e) h
    _ ≤ b + 2 * d * (50 / d * b) :=
      add_le_add_right (mul_le_mul_of_nonneg_right (hcard e) (by positivity)) _
    _ = 101 * b := by field_simp; ring

/-- Propagate the two estimates of Claim 6.3. The local discrepancy is indexed
by an oriented adjacent pair. Its list of source edges is denoted by `fan`.
The separate hypotheses for the two induction steps correspond to the
one-wheel and the three-layer cancellation arguments in Section 6.4. -/
theorem claim63_induction {A : Type*} (support : E → Finset T) (fan : A → Finset E)
    (w : ℕ → T → ℝ) {d initial edgeScale fanScale : ℝ}
    (hd : 0 < d) (hi : 0 ≤ initial)
    (hcodeg : ∀ e, ((support e).card : ℝ) ≤ 2 * d)
    (hfanCard : ∀ a, ((fan a).card : ℝ) ≤ 2 * d)
    (h0 : ∀ e, |edgeError support (w 0) e| ≤ initial)
    (hmove : ∀ t b, 0 ≤ b → (∀ e, |edgeError support (w t) e| ≤ b) →
      ∀ x, |w (t+1) x - w t x| ≤ 50 / d * b)
    (hsmallEdge : 4 * 101 ^ 2 * initial ≤ edgeScale)
    (hsmallFan : 8 * 101 ^ 2 * d * initial ≤ fanScale)
    (edgeStep : ∀ t,
      (∀ e, |edgeError support (w t) e| ≤ edgeScale * (1/2 : ℝ)^t) →
      (∀ a, |∑ e ∈ fan a, edgeError support (w t) e| ≤ fanScale * (1/2 : ℝ)^t) →
      ∀ e, |edgeError support (w (t+1)) e| ≤ edgeScale * (1/2 : ℝ)^(t+1))
    (fanStep : ∀ t,
      (∀ j : Fin 3, ∀ e, |edgeError support (w (t+j.val)) e| ≤
        edgeScale * (1/2 : ℝ)^(t+j.val)) →
      ∀ a, |∑ e ∈ fan a, edgeError support (w (t+3)) e| ≤ fanScale * (1/2 : ℝ)^(t+3)) :
    ∀ t, (∀ e, |edgeError support (w t) e| ≤ edgeScale * (1/2 : ℝ)^t) ∧
      ∀ a, |∑ e ∈ fan a, edgeError support (w t) e| ≤ fanScale * (1/2 : ℝ)^t := by
  have crude (t : ℕ) (e : E) : |edgeError support (w t) e| ≤ 101^t * initial := by
    induction t generalizing e with
    | zero => simpa using h0 e
    | succ t ih =>
      have hnon : 0 ≤ (101 : ℝ)^t * initial := by positivity
      have := edgeError_succ_le support (w t) (w (t+1)) hd hnon hcodeg ih (hmove t _ hnon ih) e
      simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using this
  have crudeFan (t : ℕ) (a : A) :
      |∑ e ∈ fan a, edgeError support (w t) e| ≤ 2 * d * (101^t * initial) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _e ∈ fan a, 101^t * initial := Finset.sum_le_sum (fun e _ => crude t e)
      _ = ((fan a).card : ℝ) * (101^t * initial) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (hfanCard a) (by positivity)
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t < 3
    · constructor
      · intro e
        apply (crude t e).trans
        interval_cases t <;> norm_num at * <;> linarith
      · intro a
        apply (crudeFan t a).trans
        have hdi := mul_nonneg hd.le hi
        interval_cases t <;> norm_num at * <;> nlinarith
    · obtain ⟨k, rfl⟩ : ∃ k, t = k+3 := ⟨t-3, by omega⟩
      exact ⟨edgeStep (k+2) (ih (k+2) (by omega)).1 (ih (k+2) (by omega)).2,
        fanStep k (fun j => (ih (k+j.val) (by omega)).1)⟩

/-- The cancellation estimate underlying the orange-vertex and disjoint-edge
cases. A constant extension count would multiply the unweighted sum exactly.
Fluctuations of size `η` cost at most `|s| η D`. -/
theorem weighted_sum_le {I : Type*} (s : Finset I) (δ count : I → ℝ) {C η D : ℝ}
    (hc : ∀ i ∈ s, |count i - C| ≤ η) (hδ : ∀ i ∈ s, |δ i| ≤ D) :
    |∑ i ∈ s, count i * δ i| ≤ |C| * |∑ i ∈ s, δ i| + s.card * (η * D) := by
  have split : (∑ i ∈ s, count i * δ i) =
      C * (∑ i ∈ s, δ i) + ∑ i ∈ s, (count i - C) * δ i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [split, ← abs_mul]
  apply (abs_add_le _ _).trans
  apply add_le_add_right
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hsum := Finset.sum_le_sum (s := s) (f := fun i => |(count i - C) * δ i|)
    (g := fun _ => η * D) (fun i hi => by
      rw [abs_mul]
      exact mul_le_mul (hc i hi) (hδ i hi) (abs_nonneg _) ((abs_nonneg _).trans (hc i hi)))
  simpa using hsum

/-- Restrict a balanced vertex sum to neighbors that avoid previously embedded
vertices. The bound counts only the forbidden neighbors. -/
theorem balanced_sum_sdiff_le {I : Type*} [DecidableEq I]
    (s forbidden : Finset I) (δ : I → ℝ) {D : ℝ}
    (hbalance : ∑ i ∈ s, δ i = 0) (hδ : ∀ i ∈ s, |δ i| ≤ D) :
    |∑ i ∈ s \ forbidden, δ i| ≤ (s ∩ forbidden).card * D := by
  have hsplit : (∑ i ∈ s \ forbidden, δ i) + ∑ i ∈ s ∩ forbidden, δ i = 0 := by
    have hdisj : Disjoint (s \ forbidden) (s ∩ forbidden) := by
      exact Finset.disjoint_left.mpr (fun _ h h' =>
        (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp h').2)
    rw [← Finset.sum_union hdisj]
    convert hbalance using 2
    ext
    simp
    tauto
  have heq := eq_neg_of_add_eq_zero_left hsplit
  rw [heq, abs_neg]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using Finset.sum_le_sum (s := s ∩ forbidden) (g := fun _ => D)
    (fun i h => hδ i (Finset.mem_inter.mp h).1)

/-- Fixed powers of `n` absorb all the constants in Section 6.4, uniformly in
the time step. For example `a = 15ε/56` and `b = ε/4` occur in (6.16). -/
theorem eventually_const_mul_decay_le (C : ℝ) {a b : ℝ} (hab : b < a) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-b) := by
  have h := ((tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)
  filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  have hp : (0 : ℝ) < n := by exact_mod_cast hnpos
  calc
    _ ≤ (n : ℝ) ^ (a - b) * (n : ℝ) ^ (-a) :=
      mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hp.le _)
    _ = _ := by rw [← Real.rpow_add hp]; ring_nf

/-- Assemble (6.13), (6.15), (6.19) and (6.21). Positions use zero-based
indices, so the two pairs requiring a third wheel are `(0,1)` and `(0,6)`.
The remainder terms keep the noninjective extensions present in v2. -/
theorem three_layer_sum_le (fanSum : ℝ) (first : Fin 7 → ℝ)
    (second : Fin 6 → Fin 7 → ℝ) (third : Fin 7 → Fin 7 → ℝ)
    (pairR : Fin 6 → ℝ) (tripleR : Fin 7 → ℝ) {leaf : ℝ} (hpos : 0 ≤ leaf)
    (htop : |fanSum| ≤ 2 * ∑ i, |first i|)
    (hlast : |first 6| ≤ leaf)
    (hpair : ∀ i, |first i.castSucc| ≤ 2 * ∑ j, |second i j| + |pairR i|)
    (hregular : ∀ i j, (i ≠ 0 ∨ (j ≠ 1 ∧ j ≠ 6)) → |second i j| ≤ leaf)
    (htriple : ∀ j, j = 1 ∨ j = 6 → |second 0 j| ≤ 2 * ∑ m, |third j m| + |tripleR j|)
    (hleaf : ∀ j, j = 1 ∨ j = 6 → ∀ m, |third j m| ≤ leaf) :
    |fanSum| ≤ 300 * leaf + 2 * (∑ i, |pairR i|) + 4 * (|tripleR 1| + |tripleR 6|) := by
  have hspecial (j : Fin 7) (hj : j = 1 ∨ j = 6) : |second 0 j| ≤ 14 * leaf + |tripleR j| := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun m _ => hleaf j hj m)
    simp at h
    linarith [htriple j hj]
  have hfirst (i : Fin 6) : |first i.castSucc| ≤
      14 * leaf + |pairR i| + (if i = 0 then 52 * leaf + 2 * (|tripleR 1| + |tripleR 6|) else 0) := by
    by_cases hi : i = 0
    · subst i
      simp only [if_true]
      have hs : (∑ j, |second 0 j|) ≤
          ∑ j : Fin 7, (if j = 1 then 14 * leaf + |tripleR 1|
            else if j = 6 then 14 * leaf + |tripleR 6| else leaf) := by
        apply Finset.sum_le_sum
        intro j _
        split_ifs with h₁ h₆
        · subst j; exact hspecial _ (Or.inl rfl)
        · subst j; exact hspecial _ (Or.inr rfl)
        · exact hregular _ _ (Or.inr ⟨h₁,h₆⟩)
      conv_rhs at hs => simp (config := { decide := true }) [Fin.sum_univ_succ]
      linarith [hpair 0]
    · simp only [if_neg hi, add_zero]
      have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hregular i j (Or.inl hi))
      simp at h
      linarith [hpair i]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hfirst i)
  simp [Finset.sum_add_distrib] at hsum
  rw [Fin.sum_univ_castSucc] at htop
  change |fanSum| ≤ 2 * ((∑ i : Fin 6, |first i.castSucc|) + |first 6|) at htop
  linarith

end FractionalTriangleDecomposition
