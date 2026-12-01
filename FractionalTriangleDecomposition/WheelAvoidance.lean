import FractionalTriangleDecomposition.GadgetEvents

/-! # Wheel avoidance, item (6) of Claim 5.6 -/

namespace FractionalTriangleDecomposition
namespace Pinwheel
open Finset Gadget
open scoped Classical unitInterval
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

set_option maxHeartbeats 650000 in
theorem through_eq_copies {S : Finset (Fin 9)} (φ : S ↪ V)
    (hv : Rooted.RootValid Wheel.pattern G φ) (x : V) :
    Rooted.through Wheel.pattern G φ x = (Finset.univ.filter (fun ψ : Pinwheel G =>
      (∀ z : S, ψ.val z.val = φ z) ∧ ∃ j, ψ.val j = x)).card := by
  unfold Rooted.through
  apply Finset.card_bij (fun c hc =>
    (⟨Rooted.embed φ c,(Gadget.preserves_iff _ Wheel.faces_three _).mp
      ((Rooted.preserves_iff_imageEdges hv c).mpr (Finset.mem_filter.mp hc).2.1)⟩ : Pinwheel G))
  · intro c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Rooted.embed_root φ c, (Finset.mem_filter.mp hc).2.2⟩
  · intro c hc d hd h
    exact Rooted.embed_injective φ (congrArg Subtype.val h)
  · intro ψ hψ
    obtain ⟨hroot,hhit⟩ := (Finset.mem_filter.mp hψ).2
    obtain ⟨c,he⟩ := Rooted.exists_candidate φ ψ.val hroot
    have hg : (Rooted.imageEdges Wheel.pattern φ c : Set (Sym2 V)) ⊆ G.edgeSet := by
      apply (Rooted.preserves_iff_imageEdges hv c).mp
      rw [he]
      exact (Gadget.preserves_iff _ Wheel.faces_three _).mpr ψ.property
    have hh : x ∈ Set.range (Rooted.embed φ c) := by rw [he]; exact hhit
    refine ⟨c,?_,?_⟩
    · simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using And.intro hg hh
    · exact Subtype.ext he

/-- Add the avoidance bounds for the two root orientations. -/
theorem avoidance_of_typical {p ε : ℝ} (ht : Rooted.Typical Wheel.pattern Wheel.root G p ε)
    (e : Edge G) (v : V) (hv : v ∉ e.val.toFinset) :
    (((copiesOver G e).filter fun ψ => ∃ j, ψ.val j = v).card : ℝ) ≤
      (Fintype.card V : ℝ)^(-ε/7) * ((copiesOver G e).card : ℝ) := by
  obtain ⟨⟨u,z⟩,hedge⟩ := Sym2.mk_surjective e.val
  have huz : G.Adj u z := by change s(u,z) ∈ G.edgeSet; rw [show s(u,z) = e.val from hedge]; exact e.property
  have hne : v ≠ u ∧ v ≠ z := by simpa [←hedge,Sym2.toFinset_mk_eq] using hv
  let S (a b : V) := Finset.univ.filter fun ψ : Pinwheel G => ψ.val 0 = a ∧ ψ.val 7 = b
  let hit : Pinwheel G → Prop := fun ψ => ∃ j, ψ.val j = v
  have orient (a b : V) (hab : G.Adj a b) (hva : v ≠ a) (hvb : v ≠ b) :
      (((S a b).filter hit).card : ℝ) ≤ (Fintype.card V : ℝ)^(-ε/7) * ((S a b).card : ℝ) := by
    let φ : ↥Wheel.root ↪ V := ordered (0 : Fin 9) 7 a b hab.ne
    have hr : Rooted.RootValid Wheel.pattern G φ := by
      intro j k hjk
      have hj : j.val = 0 ∨ j.val = 7 := by simpa [Wheel.root] using j.property
      have hk : k.val = 0 ∨ k.val = 7 := by simpa [Wheel.root] using k.property
      have hne := hjk.1
      change G.Adj (if j.val = 0 then a else b) (if k.val = 0 then a else b)
      rcases hj with hj | hj <;> rcases hk with hk | hk <;> simp_all [hab.symm]
    have hrange : v ∉ Set.range φ := by
      rintro ⟨j,h⟩
      change (if j.val = 0 then a else b) = v at h
      split at h <;> grind
    have hcount : Rooted.count Wheel.pattern G φ = (S a b).card := by
      rw [count_eq_copies φ hr]
      congr 1
      ext ψ
      simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
      exact agree_ordered ψ.val 0 7 (by decide) a b hab.ne
    have hthrough : Rooted.through Wheel.pattern G φ v = ((S a b).filter hit).card := by
      rw [through_eq_copies φ hr]
      congr 1
      ext ψ
      simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,hit]
      exact and_congr_left' (agree_ordered ψ.val 0 7 (by decide) a b hab.ne)
    simpa only [hcount,hthrough] using ht.avoidance φ v hrange
  have union : copiesOver G e = S u z ∪ S z u := by
    ext ψ
    rw [mem_copiesOver_iff, Subtype.ext_iff, ← hedge]
    change s(ψ.val 7,ψ.val 0) = s(u,z) ↔ _
    simp only [Sym2.eq_iff, Finset.mem_union, S, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hdis : Disjoint (S u z) (S z u) := Finset.disjoint_left.mpr fun ψ hp hq =>
    huz.ne ((Finset.mem_filter.mp hp).2.1.symm.trans (Finset.mem_filter.mp hq).2.1)
  change (((copiesOver G e).filter hit).card : ℝ) ≤ _
  rw [union,Finset.filter_union,Finset.card_union_of_disjoint hdis,
    Finset.card_union_of_disjoint (hdis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    Nat.cast_add,Nat.cast_add,mul_add]
  exact add_le_add (orient u z huz hne.1 hne.2) (orient z u huz.symm hne.2 hne.1)

open Filter

/-- Uniform avoidance of one prescribed external vertex, §5.6(6). -/
theorem wheelAvoidance_whp (law : Rooted.ExtensionLaw) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (p : ℕ → I) (hp : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-(4/11:ℝ)+ε) ≤ (p n:ℝ)) :
    WithHighProbability p (fun n G => ∀ (e : Edge G) (v : Fin n), v ∉ e.val.toFinset →
      (((copiesOver G e).filter fun ψ => ∃ j, ψ.val j = v).card : ℝ) ≤
      (n:ℝ)^(-ε/7) * ((copiesOver G e).card : ℝ)) := by
  have ht := law Wheel.pattern Wheel.root (11/4) ε (by norm_num)
    (SingleGadgetDensity.wheel_density_root) hε hε' p (by convert hp using 4; norm_num)
  apply ht.mono
  filter_upwards with n
  intro G hG e v hv
  have h := avoidance_of_typical hG e v (by simpa only [Sym2.mem_toFinset] using hv)
  simp only [Fintype.card_fin] at h
  convert! h using 3
  ext ψ
  simp only [mem_filter]

end
end Pinwheel
end FractionalTriangleDecomposition
