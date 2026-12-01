import FractionalTriangleDecomposition.GadgetTypicality
import FractionalTriangleDecomposition.GadgetPatterns

/-! # Bowtie and pinwheel support counts at a fixed triangle -/

namespace FractionalTriangleDecomposition
open Finset SingleGadgetDensity
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

set_option maxHeartbeats 500000 in
theorem bowtieSupport_le {n p ε : ℝ} (t : Triangle G) (hn : n = Fintype.card V) (hp : 0 ≤ p)
    (hsmall : n^(-ε/6) ≤ 1) (ht : ∀ i, Rooted.Typical Bowtie.pattern (bowtieFace i) G p ε) :
    ∑ u, ∑ v, bowtieSupport G u v t ≤ 48*n^4*p^7 := by
  subst n
  let f := fun b : Bowtie G => if bowtieWeight G b t = 0 then (0:ℝ) else 1
  have partition : (∑ u, ∑ v, bowtieSupport G u v t) = ∑ b : Bowtie G, f b := by
    rw [← Fintype.sum_prod_type (fun uv : V × V => bowtieSupport G uv.1 uv.2 t)]
    change (∑ uv : V × V, ∑ b ∈ bowtiesAt G uv.1 uv.2, f b) = _
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Bowtie G)) (fun b => (b.val 0,b.val 1)) f]
    apply Finset.sum_congr rfl
    intro uv _
    congr 1
    ext b
    simp [bowtiesAt, Prod.ext_iff]
  rw [partition]
  have hs (b : Bowtie G) (hb : bowtieWeight G b t ≠ 0) : ∃ i, (bowtieFace i).map b.val = t.val := by
    by_contra! hh
    have hne (i : Fin 4) : t ≠ b.face G i := fun he => hh i (congrArg Subtype.val he.symm)
    simp [bowtieWeight,triangleIndicator,Pi.single_eq_of_ne,hne] at hb
  have hc (i : Fin 4) (φ : ↥(bowtieFace i) ↪ V) : (Rooted.count Bowtie.pattern G φ : ℝ) ≤
      2*(Fintype.card V : ℝ)^4*p^7 := by
    have h := (abs_le.mp ((ht i).counts φ)).2
    rw [bowtie_face_scale] at h
    nlinarith [mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ (Fintype.card V : ℝ)^4*p^7)]
  have h := Gadget.support_count_le bowtieFace Bowtie.faces_three G t (fun b => bowtieWeight G b t) hs hc
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)
  · simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith

set_option maxHeartbeats 500000 in
theorem wheelSupport_le {n p ε : ℝ} (t : Triangle G) (hn : n = Fintype.card V) (hp : 0 ≤ p)
    (hsmall : n^(-ε/6) ≤ 1/24) (ht : ∀ i, Rooted.Typical Wheel.pattern (Wheel.face i) G p ε) :
    ∑ e, (∑ ψ ∈ Pinwheel.copiesOver G e, if Pinwheel.weight ψ t = 0 then (0:ℝ) else 1)
      ≤ 50*n^6*p^13 := by
  subst n
  let f := fun ψ : Pinwheel G => if ψ.weight t = 0 then (0:ℝ) else 1
  have partition : (∑ e, ∑ ψ ∈ Pinwheel.copiesOver G e, f ψ) = ∑ ψ, f ψ := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Pinwheel G)) (fun ψ => ψ.rimEdge 7) f]
    apply Finset.sum_congr rfl
    intro e _
    congr 1
    ext ψ
    simp only [Pinwheel.mem_copiesOver_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  change (∑ e, ∑ ψ ∈ Pinwheel.copiesOver G e, f ψ) ≤ _
  rw [partition]
  have hs (ψ : Pinwheel G) (hψ : ψ.weight t ≠ 0) : ∃ i, (Wheel.face i).map ψ.val = t.val := by
    by_contra! hh
    have hne (i : Fin 8) : ψ.triangle i ≠ t := fun he => hh i (congrArg Subtype.val he)
    simp [Pinwheel.weight,hne] at hψ
  have hc (i : Fin 8) (φ : ↥(Wheel.face i) ↪ V) : (Rooted.count Wheel.pattern G φ : ℝ) ≤
      (25/24)*(Fintype.card V : ℝ)^6*p^13 := by
    have h := (abs_le.mp ((ht i).counts φ)).2
    rw [wheel_face_scale] at h
    nlinarith [mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ (Fintype.card V : ℝ)^6*p^13)]
  have h := Gadget.support_count_le Wheel.face Wheel.faces_three G t (fun ψ => Pinwheel.weight ψ t) hs hc
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)
  · simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith

end
end FractionalTriangleDecomposition
