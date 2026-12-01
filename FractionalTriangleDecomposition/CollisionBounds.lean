import FractionalTriangleDecomposition.LayersCounting

/-! # Excluded extensions and normalization of layered wheels

This is the first-intersection estimate in (6.16) and (6.22). A bad child
meets one of the old vertices outside its two roots. The same rooted count
lower bound controls each appended reciprocal denominator.
-/

namespace FractionalTriangleDecomposition.Pinwheel
open Finset
open scoped Classical
noncomputable section

universe u
variable {V P : Type u} [Fintype V] {G : SimpleGraph V}

def wheelsThrough (a : G.Dart) (x : V) : Finset (Pinwheel G) :=
  (orientedCopies a).filter (fun ψ => x ∈ Finset.univ.image ψ.val)

theorem excluded_count_le (a : G.Dart) (used : Finset V) {K : ℝ}
    (h : ∀ x ∈ used \ {a.fst,a.snd}, ((wheelsThrough a x).card : ℝ) ≤ K) :
    (((orientedCopies a).filter (fun ψ => ¬fresh a used ψ)).card : ℝ) ≤
      (used \ {a.fst,a.snd}).card * K := by
  let old := used \ {a.fst,a.snd}
  have hsub : (orientedCopies a).filter (fun ψ => ¬fresh a used ψ) ⊆ old.biUnion (wheelsThrough a) := by
    intro ψ hψ
    obtain ⟨hψ, bad⟩ := Finset.mem_filter.mp hψ
    obtain ⟨x, hx, hit⟩ := Finset.not_disjoint_iff.mp (show ¬Disjoint old (Finset.univ.image ψ.val) from bad)
    exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨hψ, hit⟩⟩
  calc
    _ ≤ ((old.biUnion (wheelsThrough a)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ x ∈ old, ((wheelsThrough a x).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ old, K := Finset.sum_le_sum h
    _ = _ := by simp [old]

namespace WheelFamily

theorem child_bad_mass_le (s : WheelFamily G P) (i : Fin 7) {B K L : ℝ}
    (hB : 0 < B) (hK : 0 ≤ K)
    (hlower : ∀ e : Edge G, B ≤ ((copiesOver G e).card : ℝ))
    (hforbid : ∀ p ∈ s.paths, (((s.used p) \ {(s.root p).fst,(s.root p).snd}).card : ℝ) ≤ L)
    (hthrough : ∀ p ∈ s.paths, ∀ x ∈ s.used p \ {(s.root p).fst,(s.root p).snd},
      ((wheelsThrough (s.root p) x).card : ℝ) ≤ K) :
    (s.child i false).mass ≤ s.mass * (L*K/B) := by
  unfold mass
  change (∑ p ∈ children _ _ _, _) ≤ _
  rw [sum_children, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  let bad := (orientedCopies (s.root p)).filter (fun ψ => ¬fresh (s.root p) (s.used p) ψ)
  have hmass : (bad.card : ℝ) ≤ L*K :=
    (excluded_count_le _ _ (hthrough p hp)).trans (mul_le_mul_of_nonneg_right (hforbid p hp) hK)
  have one (ψ : Pinwheel G) : |childFactor s.factor i (p,ψ)| ≤ |s.factor p|/B := by
    change |s.factor p / ((copiesOver G (dartEdge (sourceDart ψ i))).card : ℝ)| ≤ _
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg ((copiesOver G (dartEdge (sourceDart ψ i))).card) (α := ℝ))]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hB (hlower _)
  calc
    _ ≤ ∑ _ψ ∈ bad, |s.factor p|/B := by
      convert! Finset.sum_le_sum (s := bad) (fun ψ _ => one ψ) using 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext x
      simp [bad]
    _ = (bad.card : ℝ) * (|s.factor p|/B) := by simp
    _ ≤ L*K*(|s.factor p|/B) := mul_le_mul_of_nonneg_right hmass (by positivity)
    _ = _ := by ring

/-- One more reciprocal root count multiplies the relative error by at most
two and adds at most twice the root-count tolerance. -/
theorem child_factor_error (s : WheelFamily G P) (i : Fin 7) (ok : Bool)
    {m μ η τ : ℝ} (hm : 0 < m) (hμ : 0 ≤ μ) (hηsmall : η ≤ 1/2)
    (hτ : 0 ≤ τ) (hcounts : ∀ e : Edge G, |((copiesOver G e).card : ℝ) - m| ≤ η*m)
    (hfactor : ∀ p ∈ s.paths, |s.factor p - μ| ≤ τ*μ)
    (z : P × Pinwheel G) (hz : z ∈ (s.child i ok).paths) :
    |(s.child i ok).factor z - μ/m| ≤ (2*τ + 2*η)*(μ/m) := by
  have hp : z.1 ∈ s.paths := by
    obtain ⟨p,hp,hin⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨ψ,_,rfl⟩ := Finset.mem_map.mp hin
    exact hp
  let c : ℝ := (copiesOver G (dartEdge (sourceDart z.2 i))).card
  have hδ := hcounts (dartEdge (sourceDart z.2 i))
  change |c-m| ≤ η*m at hδ
  have hpos : m/2 ≤ c := by
    nlinarith [(abs_le.mp hδ).1, mul_le_mul_of_nonneg_right hηsmall hm.le]
  have hc : 0 < c := by linarith
  have hrec := reciprocal_count_error hm hηsmall hδ
  change |s.factor z.1/c - μ/m| ≤ _
  calc
    _ = |(s.factor z.1 - μ)/c + μ*(c⁻¹-m⁻¹)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ τ*μ/(m/2) + μ*(2*η/m) := by
      rw [abs_div, abs_of_pos hc, abs_mul, abs_of_nonneg hμ]
      exact add_le_add (div_le_div₀ (mul_nonneg hτ hμ) (hfactor _ hp) (by positivity) hpos)
        (mul_le_mul_of_nonneg_left hrec hμ)
    _ = _ := by ring

/-- The two current roots are already among the used vertices. Each further
wheel can add at most seven vertices. -/
def Occupied (s : WheelFamily G P) (k : ℕ) : Prop :=
  ∀ p ∈ s.paths, (s.root p).fst ∈ s.used p ∧ (s.root p).snd ∈ s.used p ∧ (s.used p).card ≤ k

theorem initialFan_occupied (a : G.Dart) : (initialFan a).Occupied 3 := by
  intro z _
  refine ⟨by simp [initialFan, fanRoot], by simp [initialFan, fanRoot], ?_⟩
  change (({a.fst,a.snd,z.val} : Finset V)).card ≤ 3
  exact (Finset.card_insert_le _ _).trans (by have := Finset.card_le_two (a := a.snd) (b := z.val); omega)

theorem Occupied.child {s : WheelFamily G P} {k : ℕ} (h : s.Occupied k) (i : Fin 7) (ok : Bool) :
    (s.child i ok).Occupied (k+7) := by
  intro z hz
  obtain ⟨p, hp, hz⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_map.mp hz
  simp only [Finset.mem_filter, orientedCopies] at hψ
  have hroot := hψ.1.2
  have hs := h p hp
  let W := Finset.univ.image ψ.val
  change _ ∈ s.used p ∪ W ∧ _ ∈ s.used p ∪ W ∧ (s.used p ∪ W).card ≤ k+7
  refine ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
  have hinc : {(s.root p).fst,(s.root p).snd} ⊆ s.used p ∩ W := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h | h
    · subst v; exact Finset.mem_inter.mpr ⟨hs.1, hroot.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 7)⟩
    · subst v; exact Finset.mem_inter.mpr ⟨hs.2.1, hroot.2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  have hinter := Finset.card_le_card hinc
  simp only [Finset.card_pair (s.root p).fst_ne_snd] at hinter
  have hcount := Finset.card_union_add_card_inter (s.used p) W
  have hW : W.card ≤ 9 := Finset.card_image_le.trans (by simp)
  omega

omit [Fintype V] in
theorem Occupied.forbidden {s : WheelFamily G P} {k : ℕ} (h : s.Occupied k) (p : P) (hp : p ∈ s.paths) :
    (s.used p \ {(s.root p).fst,(s.root p).snd}).card ≤ k-2 := by
  have hs := h p hp
  rw [Finset.card_sdiff_of_subset (by simp [Finset.insert_subset_iff,hs.1,hs.2.1]),
    Finset.card_pair (s.root p).fst_ne_snd]
  omega

end WheelFamily
end
end FractionalTriangleDecomposition.Pinwheel
