import FractionalTriangleDecomposition.CollisionBounds

/-! # Summing the three layers of the fan expansion

At each clean leaf, divide its source-count deviation by the number of
paths. Each split appends one wheel, introduces one reciprocal root count,
and discards the children that hit an old vertex.
-/

namespace FractionalTriangleDecomposition.Pinwheel

open Finset
open scoped Classical
noncomputable section
universe u
variable {V P : Type u} [Fintype V] {G : SimpleGraph V}

theorem oriented_subset (a : G.Dart) : orientedCopies a ⊆ copiesOver G (dartEdge a) := by
  intro w hw
  obtain ⟨h₇,h₀⟩ := (mem_filter.mp hw).2
  rw [mem_copiesOver_iff]
  apply Subtype.ext
  change s(w.val 7, w.val 0) = s(a.fst,a.snd)
  rw [h₇,h₀]

/-- The through-count for both orientations, used as an upper bound for
the count in the specified orientation of the layered fan. -/
theorem orientedThrough_le {m τ : ℝ} (hτ : 0 ≤ τ)
    (hu : ∀ e : Edge G, ((copiesOver G e).card:ℝ) ≤ 2*m)
    (ha : ∀ (e : Edge G) (x : V), x ∉ e.val.toFinset →
      (((copiesOver G e).filter fun ψ => ∃ j, ψ.val j = x).card : ℝ) ≤ τ*(copiesOver G e).card)
    (a : G.Dart) (x : V) (hx : x ∉ ({a.fst,a.snd} : Finset V)) :
    ((wheelsThrough a x).card:ℝ) ≤ 2*τ*m := by
  let e := dartEdge a
  have hsub : wheelsThrough a x ⊆ (copiesOver G e).filter (fun ψ => ∃ j, ψ.val j = x) := by
    intro ψ hψ
    obtain ⟨hw,hx⟩ := mem_filter.mp hψ
    obtain ⟨j,_,hj⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨oriented_subset _ hw, j, hj⟩
  have hx' : x ∉ e.val.toFinset := by
    change x ∉ s(a.fst,a.snd).toFinset
    simpa only [Sym2.toFinset_mk_eq] using hx
  calc
    _ ≤ _ := by exact_mod_cast card_le_card hsub
    _ ≤ _ := ha e x hx'
    _ ≤ τ*(2*m) := mul_le_mul_of_nonneg_left (hu e) hτ
    _ = _ := by ring

namespace WheelFamily

theorem card_child_le (s : WheelFamily G P) (i : Fin 7) (ok : Bool) {m : ℝ}
    (hu : ∀ e : Edge G, ((copiesOver G e).card:ℝ) ≤ 2*m) :
    ((s.child i ok).paths.card : ℝ) ≤ s.paths.card*(2*m) := by
  let accepts := fun p ψ => if ok then fresh (s.root p) (s.used p) ψ else ¬fresh (s.root p) (s.used p) ψ
  have he := sum_children s.paths s.root accepts (fun _ => (1:ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at he
  calc
    _ = _ := he
    _ ≤ ∑ _p ∈ s.paths, 2*m := by
      apply sum_le_sum
      intro p _
      let _ : DecidablePred (accepts p) := fun ψ => Classical.propDecidable (accepts p ψ)
      exact (show ((((orientedCopies (s.root p)).filter (accepts p)).card : ℕ):ℝ) ≤
          ((copiesOver G (dartEdge (s.root p))).card : ℝ) by
        exact_mod_cast card_le_card ((filter_subset _ _).trans (oriented_subset _))).trans (hu _)
    _ = _ := by simp

end WheelFamily

namespace LayerShape

/-- Clean terminal paths have approximately constant source counts on
the stars centered at one of the two endpoints. -/
def LeavesControlled {k : ℕ} (tree : LayerShape k) {P : Type u} (s : WheelFamily G P) (θ : ℝ) : Prop :=
  match tree with
  | .terminal => min (s.countDeviation false) (s.countDeviation true) ≤ θ*(s.paths.card:ℝ)
  | .split children => ∀ i, (children i).LeavesControlled (s.child i true) θ

/-- At most seven child branches appear with coefficient two. The remaining
arguments track the reciprocal error and the maximum number of old vertices. -/
def costConstant (C : ℝ) : ℕ → ℝ → ℕ → ℝ
  | 0, b, _ => b+C
  | k+1, b, L => max (b+C)
      (14*(2*costConstant C k (2*b+2) (L+7) + (1+b)*(4*L)))

private theorem costConstant_nonneg (C : ℝ) (hC : 0 ≤ C) (k : ℕ) {b : ℝ} (hb : 0 ≤ b) (L : ℕ) :
    0 ≤ costConstant C k b L := by
  cases k with
  | zero => exact add_nonneg hb hC
  | succ k => exact (add_nonneg hb hC).trans (le_max_left _ _)

private theorem terminal_le (s : WheelFamily G P) {μ τ b C : ℝ} (hμ : 0 ≤ μ)
    (hfac : ∀ p ∈ s.paths, |s.factor p-μ| ≤ b*τ*μ)
    (hdev : min (s.countDeviation false) (s.countDeviation true) ≤ C*τ*(s.paths.card : ℝ)) :
    s.terminalCost μ ≤ (b+C)*τ*((s.paths.card : ℝ)*μ) := by
  unfold WheelFamily.terminalCost
  rw [abs_of_nonneg hμ]
  calc
    _ ≤ (∑ _p ∈ s.paths, b*τ*μ) + μ*(C*τ*(s.paths.card:ℝ)) :=
      add_le_add (sum_le_sum hfac) (mul_le_mul_of_nonneg_left hdev hμ)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

theorem cost_le {k : ℕ} (tree : LayerShape k) (s : WheelFamily G P)
    {m τ C : ℝ} (hm : 0 < m) (hτ : 0 ≤ τ) (hs : τ ≤ 1/2) (hC : 0 ≤ C)
    (hroot : ∀ e : Edge G, |((copiesOver G e).card : ℝ)-m| ≤ τ*m)
    (hthrough : ∀ (a : G.Dart) (x : V), x ∉ ({a.fst,a.snd} : Finset V) →
      ((wheelsThrough a x).card:ℝ) ≤ 2*τ*m)
    {μ b : ℝ} (hμ : 0 ≤ μ) (hb : 0 ≤ b) {L : ℕ} (hocc : s.Occupied L)
    (hfac : ∀ p ∈ s.paths, |s.factor p-μ| ≤ b*τ*μ)
    (hdev : tree.LeavesControlled s (C*τ)) :
    tree.cost s μ m ≤ costConstant C k b L * τ * ((s.paths.card:ℝ)*μ) := by
  have hlo (e : Edge G) : m/2 ≤ ((copiesOver G e).card:ℝ) := by
    linarith only [(abs_le.mp (hroot e)).1, mul_le_mul_of_nonneg_right hs hm.le]
  have hup (e : Edge G) : ((copiesOver G e).card:ℝ) ≤ 2*m := by
    linarith only [(abs_le.mp (hroot e)).2, mul_le_mul_of_nonneg_right hs hm.le, hm]
  induction tree generalizing P b L μ with
  | @terminal k =>
    apply (terminal_le s hμ hfac hdev).trans
    have h₁ : b+C ≤ costConstant C k b L := by
      cases k with | zero => exact le_rfl | succ k => exact le_max_left _ _
    gcongr
  | @split k children ih =>
    let N := (s.paths.card : ℝ)*μ
    let K := costConstant C k (2*b+2) (L+7)
    have hN : 0 ≤ N := by dsimp [N]; positivity
    have hK : 0 ≤ K := costConstant_nonneg C hC k (by positivity) _
    have hmass : s.mass ≤ (1+b)*N := by
      unfold WheelFamily.mass
      calc
        _ ≤ ∑ _p ∈ s.paths, (1+b)*μ := by
          apply sum_le_sum
          intro p hp
          have hh := abs_sub_le (s.factor p) μ 0
          simp only [sub_zero, abs_of_nonneg hμ] at hh
          have ht : b*τ ≤ b := by nlinarith [mul_le_mul_of_nonneg_left hs hb]
          nlinarith only [hh, hfac p hp, mul_le_mul_of_nonneg_right ht hμ]
        _ = _ := by rw [sum_const,nsmul_eq_mul]; dsimp [N]; ring
    have hg (i : Fin 7) : (children i).cost (s.child i true) (μ/m) m ≤ 2*K*τ*N := by
      have hf := s.child_factor_error i true hm hμ hs (mul_nonneg hb hτ) hroot hfac
      have hf' (p) (hp : p ∈ (s.child i true).paths) :
          |(s.child i true).factor p - μ/m| ≤ (2*b+2)*τ*(μ/m) := by
        convert hf p hp using 1; ring
      have hc := ih i (s.child i true) (div_nonneg hμ hm.le) (by positivity : 0 ≤ 2*b+2)
        (hocc.child i true) hf' (hdev i)
      have hn : ((s.child i true).paths.card:ℝ)*(μ/m) ≤ 2*N := by
        apply (mul_le_mul_of_nonneg_right (s.card_child_le i true hup) (div_nonneg hμ hm.le)).trans_eq
        dsimp [N]; field_simp
      calc
        _ ≤ K*τ*(((s.child i true).paths.card:ℝ)*(μ/m)) := hc
        _ ≤ K*τ*(2*N) := mul_le_mul_of_nonneg_left hn (mul_nonneg hK hτ)
        _ = _ := by ring
    have hbad (i : Fin 7) : (s.child i false).mass ≤ (1+b)*(4*L)*τ*N := by
      have h := s.child_bad_mass_le i (B := m/2) (K := 2*τ*m) (L := L)
        (by positivity) (by positivity) hlo
        (fun p hp => by exact_mod_cast (hocc.forbidden p hp).trans (Nat.sub_le ..))
        (fun p _ x hx => hthrough _ _ (mem_sdiff.mp hx).2)
      calc
        _ ≤ _ := h
        _ ≤ ((1+b)*N) * (L*(2*τ*m)/(m/2)) := mul_le_mul_of_nonneg_right hmass (by positivity)
        _ = _ := by field_simp; ring
    unfold cost
    calc
      _ ≤ 2 * ∑ _i : Fin 7, (2*K*τ*N + (1+b)*(4*L)*τ*N) :=
        mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => add_le_add (hg i) (hbad i))) (by norm_num)
      _ = (14*(2*K+(1+b)*(4*L)))*τ*N := by simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hτ) hN

end LayerShape

/-- The constant in the fan-count condition, common to every n,p,G. -/
def fanCostConstant (C : ℝ) : ℝ := 2*LayerShape.costConstant C 3 0 3

theorem fanCountCost_le (a : G.Dart) {m τ C d : ℝ} (hm : 0 < m) (hτ : 0 ≤ τ)
    (hs : τ ≤ 1/2) (hC : 0 ≤ C)
    (hroot : ∀ e : Edge G, |((copiesOver G e).card:ℝ)-m| ≤ τ*m)
    (hthrough : ∀ (a : G.Dart) (x : V), x ∉ ({a.fst,a.snd} : Finset V) →
      ((wheelsThrough a x).card:ℝ) ≤ 2*τ*m)
    (hpaths : ((initialFan a).paths.card:ℝ) ≤ 2*d)
    (hdev : (LayerShape.split LayerShape.fanSubtree).LeavesControlled (initialFan a) (C*τ)) :
    fanCountCost m a ≤ fanCostConstant C*d*τ := by
  have h := LayerShape.cost_le (.split LayerShape.fanSubtree) (initialFan a) hm hτ hs hC
    hroot hthrough (μ := 1) (b := 0) (by norm_num) (by norm_num)
    (WheelFamily.initialFan_occupied a) (by simp [initialFan]) hdev
  change fanCountCost m a ≤ _ at h
  simp only [mul_one] at h
  have hK := LayerShape.costConstant_nonneg C hC 3 (b := 0) (by norm_num) 3
  calc
    _ ≤ _ := h
    _ ≤ LayerShape.costConstant C 3 0 3 * τ * (2*d) := mul_le_mul_of_nonneg_left hpaths (by positivity)
    _ = _ := by unfold fanCostConstant; ring

end
end FractionalTriangleDecomposition.Pinwheel
