import FractionalTriangleDecomposition.PolynomialMoments
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.Fin

/-! # Summing overlap patterns in a fixed moment

The union of the edges seen so far has bounded size at fixed moment order.
Grouping the next monomial by its intersection with that union gives the
same positive-order derivative sums that enter the Kim–Vu argument.
-/

namespace FractionalTriangleDecomposition.PolynomialMoments

open Finset
open scoped Classical
noncomputable section
variable {J L : Type*} [Fintype L] (F : L → Finset J)

def used {m : ℕ} (x : Fin m → L) : Finset J := univ.biUnion (F ∘ x)
def overlaps {m : ℕ} (x : Fin m → L) (i : Fin m) : Prop :=
  ∃ j, i < j ∧ ¬Disjoint (F (x i)) (F (x j))
def hits {m : ℕ} (x : Fin m → L) : ℕ :=
  ∑ i, if overlaps F x i then 1 else 0

omit [Fintype L] in
theorem used_cons {m : ℕ} (v : L) (x : Fin m → L) :
    used F (Fin.cons v x) = F v ∪ used F x := by
  ext e
  simp [used, Fin.exists_fin_succ]

omit [Fintype L] in
theorem hits_cons {m : ℕ} (v : L) (x : Fin m → L) :
    hits F (Fin.cons v x) = (if Disjoint (F v) (used F x) then 0 else 1) + hits F x := by
  have h₀ : overlaps F (Fin.cons v x) 0 ↔ ¬Disjoint (F v) (used F x) := by
    simp [overlaps, used, Fin.exists_fin_succ, disjoint_biUnion_right]
  have h₁ (i : Fin m) : overlaps F (Fin.cons v x) i.succ ↔ overlaps F x i := by
    simp [overlaps, Fin.exists_fin_succ]
  unfold hits
  rw [Fin.sum_univ_succ]
  simp only [h₀, h₁, ite_not]

omit [Fintype L] in
theorem used_reverse {m : ℕ} (x : Fin m → L) : used F (x ∘ Fin.rev) = used F x := by
  ext e
  simp only [used, mem_biUnion, mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨i,h⟩ => ⟨i.rev,h⟩, fun ⟨i,h⟩ => ⟨i.rev,by simpa using h⟩⟩

omit [Fintype L] in
theorem hits_or_reverse {m : ℕ} (x : Fin m → L)
    (hn : ∀ i, ∃ j, j ≠ i ∧ ¬Disjoint (F (x i)) (F (x j))) :
    m ≤ hits F x + hits F (x ∘ Fin.rev) := by
  have he (i : Fin m) : overlaps F x i ∨ overlaps F (x ∘ Fin.rev) i.rev := by
    obtain ⟨j,hj,hd⟩ := hn i
    rcases lt_or_gt_of_ne hj with h | h
    · exact Or.inr ⟨j.rev,Fin.rev_lt_rev.mpr h,by simpa using hd⟩
    · exact Or.inl ⟨j,h,hd⟩
  unfold hits
  rw [← Equiv.sum_comp Fin.revPerm (fun i => if overlaps F (x ∘ Fin.rev) i then 1 else 0),
    ← Finset.sum_add_distrib]
  calc
    m = ∑ _ : Fin m, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      rcases he i with h | h
      · simp [h]
      · change _ ≤ _ + (if overlaps F (x ∘ Fin.rev) i.rev then 1 else 0)
        simp [h]

def step (p R : ℝ) (A : Finset J) (v : L) : ℝ :=
  p^((F v \ A).card) * (if Disjoint (F v) A then 1 else R)

theorem step_sum_le {p R M D : ℝ} (hp : 0 ≤ p) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hmean : ∑ v, p^(F v).card ≤ M)
    (hderiv : ∀ B : Finset J, B.Nonempty →
      (∑ v, if B ⊆ F v then p^((F v \ B).card) else 0) ≤ D)
    (A : Finset J) :
    ∑ v, step F p R A v ≤ M + (2:ℝ)^A.card*(R*D) := by
  let f (v : L) := F v ∩ A
  let cost (B : Finset J) := if B = ∅ then M else R*D
  have htot (B : Finset J) : (∑ v ∈ univ.filter (fun v => f v = B), step F p R A v) ≤ cost B := by
    by_cases hb : B = ∅
    · subst B
      calc
        _ = ∑ v ∈ univ.filter (fun v => f v = ∅), p^(F v).card := by
          apply sum_congr rfl
          intro v hv
          have hd := Finset.disjoint_iff_inter_eq_empty.mpr (mem_filter.mp hv).2
          simp [step, hd, Finset.sdiff_eq_self_of_disjoint hd]
        _ ≤ _ := (sum_le_univ_sum_of_nonneg (fun _ => pow_nonneg hp _)).trans (by simpa [cost] using hmean)
    · calc
        _ = R*∑ v ∈ univ.filter (fun v => f v = B), p^((F v \ B).card) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro v hv
          have hf := (mem_filter.mp hv).2
          have hd : ¬Disjoint (F v) A := fun hd => hb (hf.symm.trans (Finset.disjoint_iff_inter_eq_empty.mp hd))
          rw [step, if_neg hd, mul_comm, ← hf]
          have hs : F v \ A = F v \ f v := by ext j; simp [f]
          rw [hs]
        _ ≤ R*∑ v, (if B ⊆ F v then p^((F v \ B).card) else 0) := by
          gcongr
          rw [sum_filter]
          apply sum_le_sum
          intro v _
          by_cases he : f v = B
          · have hsub : B ⊆ F v := he ▸ inter_subset_left
            simp [he,hsub]
          · simp [he]; positivity
        _ ≤ cost B := by simpa [cost, hb] using mul_le_mul_of_nonneg_left (hderiv B (nonempty_iff_ne_empty.mpr hb)) hR
  calc
    _ = ∑ B ∈ A.powerset, ∑ v ∈ univ.filter (fun v => f v = B), step F p R A v :=
      (sum_fiberwise_of_maps_to (fun v _ => mem_powerset.mpr (inter_subset_right (s₁ := F v) (s₂ := A))) _).symm
    _ ≤ ∑ B ∈ A.powerset, cost B := sum_le_sum fun B _ => htot B
    _ ≤ _ := by
      calc
        _ ≤ ∑ B ∈ A.powerset, ((if B = ∅ then M else 0) + R*D) := by
          apply sum_le_sum
          intro B _
          by_cases hb : B = ∅ <;> simp [cost, hb, mul_nonneg hR hD]
        _ = _ := by simp [sum_add_distrib]

def tiltedMass (p R : ℝ) {m : ℕ} (x : Fin m → L) : ℝ :=
  p^(used F x).card * R^(hits F x)

omit [Fintype L] in
theorem tiltedMass_cons (p R : ℝ) {m : ℕ} (v : L) (x : Fin m → L) :
    tiltedMass F p R (Fin.cons v x) = step F p R (used F x) v * tiltedMass F p R x := by
  rw [tiltedMass, used_cons, hits_cons, ← Finset.sdiff_union_self_eq_union (s := F v),
    card_union_of_disjoint Finset.sdiff_disjoint, pow_add, pow_add, step, tiltedMass]
  split_ifs <;> simp <;> ring

omit [Fintype L] in
theorem card_used_le (k : ℕ) (hk : ∀ v, (F v).card ≤ k) {m : ℕ} (x : Fin m → L) :
    (used F x).card ≤ m*k := by
  apply card_biUnion_le.trans
  exact (sum_le_sum (fun i (_ : i ∈ univ) => hk (x i))).trans_eq (by simp)

theorem sum_tiltedMass_le {p R M D : ℝ} (hp : 0 ≤ p) (hR : 0 ≤ R) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hmean : ∑ v, p^(F v).card ≤ M)
    (hderiv : ∀ B : Finset J, B.Nonempty →
      (∑ v, if B ⊆ F v then p^((F v \ B).card) else 0) ≤ D)
    (k N : ℕ) (hk : ∀ v, (F v).card ≤ k) (m : ℕ) (hm : m ≤ N) :
    ∑ x : Fin m → L, tiltedMass F p R x ≤ (M+2^(N*k)*(R*D))^m := by
  induction m with
  | zero => simp [tiltedMass, used, hits]
  | succ m ih =>
    let B : ℝ := M+2^(N*k)*(R*D)
    have hB : 0 ≤ B := by dsimp [B]; positivity
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => L)).sum_comp (tiltedMass F p R),
      Fintype.sum_prod_type, Finset.sum_comm, pow_succ]
    change (∑ x : Fin m → L, ∑ v : L, tiltedMass F p R (Fin.cons v x)) ≤ _
    calc
      _ = ∑ x : Fin m → L, (∑ v, step F p R (used F x) v)*tiltedMass F p R x := by
        simp only [tiltedMass_cons, sum_mul]
      _ ≤ ∑ x : Fin m → L, B*tiltedMass F p R x := by
        apply sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_right _ (by unfold tiltedMass; positivity)
        apply (step_sum_le F hp hR hD hmean hderiv _).trans
        dsimp [B]
        have hc : (used F x).card ≤ N*k := (card_used_le F k hk x).trans (Nat.mul_le_mul_right k (by omega : m ≤ N))
        gcongr
        norm_num
      _ ≤ _ := by
        rw [← mul_sum, mul_comm]
        exact mul_le_mul_of_nonneg_right (ih (by omega)) hB

end
end FractionalTriangleDecomposition.PolynomialMoments
