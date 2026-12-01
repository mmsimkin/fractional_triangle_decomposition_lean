import FractionalTriangleDecomposition.ColoredSourceCounts

/-! # Bounding the exceptional source fibers relative to their total count -/

namespace FractionalTriangleDecomposition.Pinwheel.WheelFamily
open Finset
open scoped Classical
noncomputable section

universe u
variable {V P : Type u} {I : Type*} [Fintype V] {G : SimpleGraph V} (s : WheelFamily G P)

/-- Count each path in its unique red-green and orange fiber. -/
theorem sum_colorFiber (flip : Bool) (pre : P → I) (greens : Finset I)
    (hg : ∀ p ∈ s.paths, pre p ∈ greens) :
    ∑ g ∈ greens, ∑ x : V, (s.colorFiber flip pre g x : ℝ) = s.paths.card := by
  unfold colorFiber
  have hs (g : I) : ∑ x : V, ((s.paths.filter fun p => pre p = g ∧ (s.ends flip p).snd = x).card:ℝ) =
      (s.paths.filter fun p => pre p = g).card := by
    have he (x : V) := Finset.filter_filter (s := s.paths) (p := fun p => pre p = g)
      (q := fun p => (s.ends flip p).snd = x)
    simp_rw [← he]
    exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := fun p => (s.ends flip p).snd)
      (fun p _ => mem_univ ((s.ends flip p).snd)) |>.symm
  simp_rw [hs]
  exact_mod_cast (Finset.card_eq_sum_card_fiberwise hg).symm

/-- Typical completion counts and a small forbidden set imply cancellation
on the scale of the total number of accepted paths. -/
theorem colored_relative (flip : Bool) (pre : P → I) (greens : Finset I)
    (anchor : I → V) (used : I → Finset V) {C τ : ℝ} (hC : 0 ≤ C) (hτ : 0 ≤ τ) (hsmall : τ ≤ 1/2)
    (hg : ∀ p ∈ s.paths, pre p ∈ greens) (ha : ∀ p ∈ s.paths, (s.ends flip p).fst = anchor (pre p))
    (hused : ∀ g ∈ greens, ((used g).card:ℝ) ≤ τ*G.degree (anchor g))
    (hbad : ∀ g ∈ greens, ∀ x ∈ used g, s.colorFiber flip pre g x = 0)
    (hclose : ∀ g ∈ greens, ∀ x ∈ G.neighborFinset (anchor g), x ∉ used g →
      |(s.colorFiber flip pre g x : ℝ) - C| ≤ τ*C) :
    s.countDeviation flip ≤ 16*τ*s.paths.card := by
  have h := s.colored_countDeviation_le flip pre greens anchor used hC hτ hg ha hbad hclose
  apply h.trans
  rw [← s.sum_colorFiber flip pre greens hg, mul_sum, mul_sum greens _ (16*τ)]
  apply sum_le_sum
  intro g hgreen
  let N := G.neighborFinset (anchor g) \ used g
  have hc := Finset.card_sdiff_add_card_inter (G.neighborFinset (anchor g)) (used g)
  have hb := card_le_card (inter_subset_right (s₁ := G.neighborFinset (anchor g)) (s₂ := used g))
  have hn : G.degree (anchor g) ≤ N.card + (used g).card := by
    rw [← G.card_neighborFinset_eq_degree]
    change _ ≤ (G.neighborFinset (anchor g) \ used g).card + _
    omega
  have hu := hused g hgreen
  have hd : (G.degree (anchor g):ℝ) ≤ 2*N.card := by
    linarith only [show (G.degree (anchor g):ℝ) ≤ N.card+(used g).card by exact_mod_cast hn,
      hu, mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (G.degree (anchor g)))]
  have hN : (N.card:ℝ)*(C/2) ≤ ∑ x : V, (s.colorFiber flip pre g x:ℝ) := by
    calc
      _ = ∑ _x ∈ N, C/2 := by simp
      _ ≤ ∑ x ∈ N, (s.colorFiber flip pre g x:ℝ) := by
        apply sum_le_sum
        intro x hx
        have he := (abs_le.mp (hclose g hgreen x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)).1
        linarith only [he,mul_le_mul_of_nonneg_right hsmall hC]
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
  have hc' : (G.degree (anchor g):ℝ)*C ≤ 4*∑ x : V, (s.colorFiber flip pre g x:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_right hd hC,hN]
  linarith only [mul_le_mul_of_nonneg_right hu hC, mul_le_mul_of_nonneg_left hc' hτ]

end
end FractionalTriangleDecomposition.Pinwheel.WheelFamily
