import FractionalTriangleDecomposition.Iteration
import FractionalTriangleDecomposition.Pinwheel
import FractionalTriangleDecomposition.Incidence

/-! # From the pinwheel cancellation estimates to an FTD

The estimates entering the two induction steps are stated uniformly over
vertex-balanced inputs. All constants and all iteration indices are quantified.
The last theorem applies these estimates to the actual operator (6.8).
-/

namespace FractionalTriangleDecomposition

open Filter Topology
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- For an oriented edge `uv`, the edges `uz` as `z` runs through common neighbors. -/
def commonNeighborEdges (a : G.Dart) : Finset (Edge G) :=
  Finset.univ.map
    (⟨fun z : G.commonNeighbors a.fst a.snd => ⟨s(a.fst, (z : V)), z.property.1⟩,
      fun z z' h => by
        apply Subtype.ext
        have hh := congrArg Subtype.val h
        change s(a.fst, (z : V)) = s(a.fst, (z' : V)) at hh
        simp at hh
        rcases hh with hh | ⟨h₁,h₂⟩
        · exact hh
        · exact h₂.trans h₁⟩ : G.commonNeighbors a.fst a.snd ↪ Edge G)

@[simp] theorem card_commonNeighborEdges (a : G.Dart) :
    (commonNeighborEdges G a).card = Fintype.card (G.commonNeighbors a.fst a.snd) := by
  simp [commonNeighborEdges]

abbrev wheelError (w : Triangle G → ℝ) := edgeError (incidentTriangles G) w

def fanError (w : Triangle G → ℝ) (a : G.Dart) : ℝ :=
  ∑ e ∈ commonNeighborEdges G a, wheelError G w e

/-- The two uniform cancellation estimates in the induction step of Claim 6.3.
Here `d = np²`, and `q = n^(-ε/7)`. The three layers use the discrepancies
of the preceding three weightings. -/
structure WheelCancellation (d q C : ℝ) : Prop where
  edge : ∀ (w : Triangle G → ℝ) (D L : ℝ), VertexBalanced G w →
    0 ≤ D → 0 ≤ L → (∀ e, |wheelError G w e| ≤ D) → (∀ a, |fanError G w a| ≤ L) →
    ∀ e, |wheelError G (Pinwheel.adjust G w) e| ≤ C * (L / d + q * D)
  fan : ∀ (w : Triangle G → ℝ) (D : ℝ), VertexBalanced G w → 0 ≤ D →
    (∀ j : Fin 3, ∀ e, |wheelError G ((Pinwheel.adjust G)^[j.val] w) e| ≤ D) →
    ∀ a, |fanError G ((Pinwheel.adjust G)^[3] w) a| ≤ C * d * q * D

/-- Finite inequalities absorbed by the phrases "sufficiently large" in §6.4.
The parameter `C` bounds the constants in the two cancellation estimates. -/
structure IterationScales (n ε C : ℝ) : Prop where
  one_le : 1 ≤ n
  initial : n ^ (-ε / 6) ≤ 1 / 2
  budget : n ^ (-ε / 8) ≤ 1 / 200
  base : 24 * 101^2 * n ^ (-ε / 6) ≤ n ^ (-ε / 7)
  edge : 4 * C * n ^ (-ε / 7) ≤ n ^ (-ε / 8)
  fan : 8 * C * n ^ (-ε / 8) ≤ 1

theorem eventually_iteration_scales {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, IterationScales n ε C := by
  have h₁ := eventually_const_mul_decay_le 2 (a := ε / 6) (b := 0) (by positivity)
  have h₂ := eventually_const_mul_decay_le 200 (a := ε / 8) (b := 0) (by positivity)
  have h₃ := eventually_const_mul_decay_le (24 * 101^2) (a := ε / 6) (b := ε / 7) (by linarith)
  have h₄ := eventually_const_mul_decay_le (4 * C) (a := ε / 7) (b := ε / 8) (by linarith)
  have h₅ := eventually_const_mul_decay_le (8 * C) (a := ε / 8) (b := 0) (by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℕ), h₁, h₂, h₃, h₄, h₅] with n hn h1 h2 h3 h4 h5
  simp only [neg_zero, Real.rpow_zero] at h1 h2 h5
  exact ⟨by exact_mod_cast hn, by rw [neg_div]; linarith, by rw [neg_div]; linarith,
    by simpa only [neg_div] using h3, by simpa only [neg_div] using h4, by simpa only [neg_div] using h5⟩

/-- Equation (6.9). -/
def wheelIterates (w₀ : Triangle G → ℝ) (t : ℕ) : Triangle G → ℝ :=
  (Pinwheel.adjust G)^[t] w₀

@[simp] theorem wheelIterates_zero (w₀ : Triangle G → ℝ) : wheelIterates G w₀ 0 = w₀ := rfl

theorem wheelIterates_succ (w₀ : Triangle G → ℝ) (t : ℕ) :
    wheelIterates G w₀ (t+1) = Pinwheel.adjust G (wheelIterates G w₀ t) :=
  Function.iterate_succ_apply' _ _ _

theorem wheelIterates_add (w₀ : Triangle G → ℝ) (t j : ℕ) :
    wheelIterates G w₀ (t+j) = (Pinwheel.adjust G)^[j] (wheelIterates G w₀ t) := by
  rw [Nat.add_comm, wheelIterates, Function.iterate_add_apply]
  rfl

/-- Section 6.4 on a fixed graph. Start with the weighting of Lemma 6.2,
apply the pinwheels, and pass to the limit. -/
theorem ftd_of_wheel_cancellation {n p ε C : ℝ} (hp : 0 < p) (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (hC : 0 ≤ C) (scales : IterationScales n ε C)
    (w₀ : Triangle G → ℝ) (hb : VertexBalanced G w₀)
    (hstart : ∀ x, |w₀ x - 1/(n*p^2)| ≤ n^(-ε/6)/(n*p^2))
    (hcodeg : ∀ u v, G.Adj u v →
      |(Fintype.card (G.commonNeighbors u v) : ℝ) - n*p^2| ≤ n^(-(1:ℝ)/10)*(n*p^2))
    (hcopies : ∀ e, n^7*p^15 ≤ ((Pinwheel.copiesOver G e).card : ℝ))
    (hsupport : ∀ x, ∑ e, (∑ ψ ∈ Pinwheel.copiesOver G e,
      if Pinwheel.weight ψ x = 0 then (0 : ℝ) else 1) ≤ 50*n^6*p^13)
    (cancel : WheelCancellation G (n*p^2) (n^(-ε/7)) C) :
    ∃ φ, (∀ x, Tendsto (fun t => wheelIterates G w₀ t x) atTop (𝓝 (φ x))) ∧
      IsFractionalTriangleDecomposition G φ := by
  let d := n*p^2
  let η := n^(-ε/6)
  let q := n^(-ε/7)
  let r := n^(-ε/8)
  let κ := n^(-(1:ℝ)/10)
  let w := wheelIterates G w₀
  have hn : 0 < n := by linarith [scales.one_le]
  have hd : 0 < d := by dsimp [d]; positivity
  have hη : 0 ≤ η := Real.rpow_nonneg hn.le _
  have hq : 0 ≤ q := Real.rpow_nonneg hn.le _
  have hr : 0 ≤ r := Real.rpow_nonneg hn.le _
  have hηsmall : η ≤ 1/2 := scales.initial
  have hrsmall : r ≤ 1/200 := scales.budget
  have hkη : κ ≤ η := Real.rpow_le_rpow_of_exponent_le scales.one_le (by linarith)
  have hqr : q ≤ r := Real.rpow_le_rpow_of_exponent_le scales.one_le (by linarith)
  have hcard (e : Edge G) : |((incidentTriangles G e).card : ℝ) - d| ≤ κ*d := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | h u v =>
      have ha : G.Adj u v := he
      simpa [← pairTriangles_of_adj G ha, card_pairTriangles G ha, d, κ] using hcodeg u v ha
  have hdouble {c : ℝ} (hc : |c-d| ≤ κ*d) : c ≤ 2*d := by
    have hkd : κ*d ≤ 1*d := mul_le_mul_of_nonneg_right (by linarith) hd.le
    linarith [(abs_le.mp hc).2]
  have hbalance (t : ℕ) : VertexBalanced G (w t) := by
    induction t with
    | zero => exact hb
    | succ t ih =>
      change VertexBalanced G (wheelIterates G w₀ (t+1))
      rw [wheelIterates_succ]
      exact Pinwheel.vertexBalanced_adjust G _ ih
  have hmove (t : ℕ) (b : ℝ) (hb' : 0 ≤ b) (he : ∀ e, |wheelError G (w t) e| ≤ b)
      (x : Triangle G) : |w (t+1) x - w t x| ≤ 50/d*b := by
    rw [show w (t+1) = _ from wheelIterates_succ G w₀ t, mul_comm]
    exact Pinwheel.abs_adjust_sub_le G _ _ hn hp hb' he hcopies (hsupport x)
  have h0 (e : Edge G) : |wheelError G (w 0) e| ≤ 3*η := by
    apply (edgeError_initial_le _ w₀ hd hη hstart hcard e).trans
    have hh := mul_le_mul_of_nonneg_right (show 1+κ ≤ 2 by linarith) hη
    linarith
  have hbase : 24*101^2*η ≤ q := scales.base
  have hedge : 4*C*q ≤ r := scales.edge
  have hfan : 8*C*r ≤ 1 := scales.fan
  have hbounds := claim63_induction (incidentTriangles G) (commonNeighborEdges G) w hd
      (show 0 ≤ 3*η by positivity) (fun e => hdouble (hcard e))
      (fun a => by rw [card_commonNeighborEdges]; exact hdouble (hcodeg _ _ a.adj)) h0 hmove
      (edgeScale := r) (fanScale := d*q) (by linarith) (by nlinarith [mul_le_mul_of_nonneg_left hbase hd.le])
  have hbounds' : ∀ t, (∀ e, |wheelError G (w t) e| ≤ r*(1/2:ℝ)^t) ∧
      (∀ a, |fanError G (w t) a| ≤ (d*q)*(1/2:ℝ)^t) := by
    apply hbounds
    · intro t hE hF e
      let b := (1/2:ℝ)^t
      have hb₀ : 0 ≤ b := by dsimp [b]; positivity
      rw [show w (t+1) = _ from wheelIterates_succ G w₀ t, pow_succ]
      apply (cancel.edge _ (r*b) (d*q*b) (hbalance t) (by positivity) (by positivity) hE hF e).trans
      have hrb := mul_le_mul_of_nonneg_left (show r ≤ 1 by linarith) (mul_nonneg hq hb₀)
      have h₁ : (d*q*b)/d + q*(r*b) ≤ 2*q*b := by
        rw [show (d*q*b)/d = q*b by field_simp]
        linarith only [show q * b * r ≤ q * b * 1 by exact hrb, mul_assoc q b r, mul_comm b r]
      have h₂ := mul_le_mul_of_nonneg_left h₁ hC
      have h₃ := mul_le_mul_of_nonneg_right hedge hb₀
      change _ ≤ r * (b * (1/2))
      linarith only [h₂, h₃]
    · intro t he a
      let b := (1/2:ℝ)^t
      have hb₀ : 0 ≤ b := by dsimp [b]; positivity
      have hj (j : Fin 3) (e : Edge G) :
          |wheelError G ((Pinwheel.adjust G)^[j.val] (w t)) e| ≤ r*b := by
        rw [← wheelIterates_add G w₀ t j.val]
        apply (he j e).trans
        apply mul_le_mul_of_nonneg_left _ hr
        rw [pow_add]
        exact mul_le_of_le_one_right hb₀ (pow_le_one₀ (by norm_num) (by norm_num))
      rw [show w (t+3) = _ from wheelIterates_add G w₀ t 3, pow_add]
      apply (cancel.fan _ (r*b) (hbalance t) (by positivity) hj a).trans
      have := mul_le_mul_of_nonneg_right hfan (mul_nonneg (mul_nonneg hd.le hq) hb₀)
      change _ ≤ d*q*(b*(1/2:ℝ)^3)
      linarith only [this]
  apply exists_limit_ftd_of_claim63 (incidentTriangles G) w hd hrsmall
    (fun t => r*(1/2:ℝ)^t) (fun _ => le_rfl) _ (fun t => (hbounds' t).1)
  · intro x
    have h := (abs_le.mp (hstart x)).1
    change 1/(2*d) ≤ w₀ x
    change -(η/d) ≤ w₀ x - 1/d at h
    field_simp [hd] at h ⊢
    linarith
  · intro t x
    rw [abs_sub_comm]
    exact hmove t _ (by positivity) (hbounds' t).1 x

end
end FractionalTriangleDecomposition
