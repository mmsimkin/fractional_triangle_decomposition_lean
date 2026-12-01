import FractionalTriangleDecomposition.GadgetTypicality
import FractionalTriangleDecomposition.GadgetPatterns
import FractionalTriangleDecomposition.WheelLayers

/-! # Prescribing either orientation of the two root vertices -/

namespace FractionalTriangleDecomposition
open Finset SingleGadgetDensity
open scoped Classical
noncomputable section
open Gadget

def Gadget.ordered {U V : Type*} [DecidableEq U] (a b : U) (x y : V) (hxy : x ≠ y) :
    ↥({a,b} : Finset U) ↪ V where
  toFun j := if j.val = a then x else y
  inj' j k h := by
    have hj := j.property
    have hk := k.property
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj hk
    apply Subtype.ext
    dsimp only at h
    split at h <;> split at h <;> grind

theorem Gadget.agree_ordered {U V : Type*} [DecidableEq U] (f : U ↪ V) (a b : U) (hab : a ≠ b)
    (x y : V) (hxy : x ≠ y) :
    (∀ j : ↥({a,b} : Finset U), f j.val = ordered a b x y hxy j) ↔ f a = x ∧ f b = y := by
  constructor
  · intro h
    have ha := h ⟨a,by simp⟩
    have hb := h ⟨b,by simp⟩
    change f a = (if a = a then x else y) at ha
    change f b = (if b = a then x else y) at hb
    exact ⟨by simpa using ha,by simpa [hab.symm] using hb⟩
  · intro h j
    have hj := j.property
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    change f j.val = if j.val = a then x else y
    rcases hj with hj | hj
    · simp [hj, h.1]
    · simp [hj, hab.symm, h.2]

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem bowtie_root_typical {p ε : ℝ} (ht : Rooted.Typical Bowtie.pattern bowtieRoots G p ε)
    (u v : V) (huv : u ≠ v) :
    |((bowtiesAt G u v).card : ℝ) - (Fintype.card V : ℝ)^5*p^10| ≤
      (Fintype.card V : ℝ)^(-ε/6)*((Fintype.card V : ℝ)^5*p^10) := by
  let φ : ↥bowtieRoots ↪ V := ordered (0 : Fin 7) 1 u v huv
  have hv : Rooted.RootValid Bowtie.pattern G φ := by
    intro x y hxy
    have hsep : ∀ x y : Fin 7, y ∈ bowtieRoots → x ∈ bowtieRoots → ¬Bowtie.pattern.Adj x y := by decide
    exact (hsep x.val y.val y.property x.property hxy).elim
  have heq : Rooted.count Bowtie.pattern G φ = (bowtiesAt G u v).card := by
    rw [Gadget.count_eq_copies bowtieFace Bowtie.faces_three G φ hv]
    congr 1
    ext b
    simp only [bowtiesAt, Finset.mem_filter, Finset.mem_univ, true_and]
    exact agree_ordered b.val 0 1 (by decide) u v huv
  simpa only [heq, bowtie_root_scale] using ht.counts φ

theorem wheel_root_typical {p ε : ℝ} (ht : Rooted.Typical Wheel.pattern Wheel.root G p ε)
    (e : Edge G) :
    |((Pinwheel.copiesOver G e).card : ℝ) - 2*(Fintype.card V : ℝ)^7*p^15| ≤
      (Fintype.card V : ℝ)^(-ε/6)*(2*(Fintype.card V : ℝ)^7*p^15) := by
  obtain ⟨⟨u,v⟩,hedge⟩ := Sym2.mk_surjective e.val
  have huv : G.Adj u v := by change s(u,v) ∈ G.edgeSet; rw [show s(u,v) = e.val from hedge]; exact e.property
  let S (x y : V) := Finset.univ.filter fun ψ : Pinwheel G => ψ.val 0 = x ∧ ψ.val 7 = y
  have one (x y : V) (hxy : G.Adj x y) :
      |((S x y).card : ℝ) - (Fintype.card V : ℝ)^7*p^15| ≤
        (Fintype.card V : ℝ)^(-ε/6)*((Fintype.card V : ℝ)^7*p^15) := by
    let φ : ↥Wheel.root ↪ V := ordered (0 : Fin 9) 7 x y hxy.ne
    have hv : Rooted.RootValid Wheel.pattern G φ := by
      intro a b hab
      have ha : a.val = 0 ∨ a.val = 7 := by simpa [Wheel.root] using a.property
      have hb : b.val = 0 ∨ b.val = 7 := by simpa [Wheel.root] using b.property
      have hne := hab.1
      change G.Adj (if a.val = 0 then x else y) (if b.val = 0 then x else y)
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp_all [hxy.symm]
    have hs : Rooted.count Wheel.pattern G φ = (S x y).card := by
      rw [Pinwheel.count_eq_copies φ hv]
      congr 1
      ext ψ
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact agree_ordered ψ.val 0 7 (by decide) x y hxy.ne
    simpa only [hs, wheel_root_scale] using ht.counts φ
  have union : Pinwheel.copiesOver G e = S u v ∪ S v u := by
    ext ψ
    rw [Pinwheel.mem_copiesOver_iff, Subtype.ext_iff, ← hedge]
    change s(ψ.val 7,ψ.val 0) = s(u,v) ↔ _
    simp only [Sym2.eq_iff, Finset.mem_union, S, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hdis : Disjoint (S u v) (S v u) := Finset.disjoint_left.mpr fun ψ hp hq =>
    huv.ne ((Finset.mem_filter.mp hp).2.1.symm.trans (Finset.mem_filter.mp hq).2.1)
  have h := (abs_add_le (((S u v).card:ℝ) - (Fintype.card V:ℝ)^7*p^15)
    (((S v u).card:ℝ) - (Fintype.card V:ℝ)^7*p^15)).trans (add_le_add (one u v huv) (one v u huv.symm))
  rw [union, Finset.card_union_of_disjoint hdis, Nat.cast_add]
  calc
    _ = |(((S u v).card:ℝ) - (Fintype.card V:ℝ)^7*p^15) +
        (((S v u).card:ℝ) - (Fintype.card V:ℝ)^7*p^15)| := congrArg abs (by ring)
    _ ≤ _ := h
    _ = _ := by ring

end
end FractionalTriangleDecomposition
