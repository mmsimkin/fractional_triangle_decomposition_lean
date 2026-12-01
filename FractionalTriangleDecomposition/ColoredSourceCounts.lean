import FractionalTriangleDecomposition.SourceCounts

/-! # Cancellation for the colored source patterns

Fix the red and green images. Their anchor is the tail of the source edge.
The orange vertex can occupy every neighbor except for the previously used
vertices. The completion count on the remaining neighbors is almost constant.
-/

namespace FractionalTriangleDecomposition.Pinwheel.WheelFamily
open Finset
open scoped Classical
noncomputable section

universe u
variable {V P : Type u} {I : Type*} [Fintype V] {G : SimpleGraph V} (s : WheelFamily G P)

/-- Fiber count after fixing the red-green prefix and the orange image. -/
def colorFiber (flip : Bool) (pre : P → I) (g : I) (x : V) :=
  (s.paths.filter fun p => pre p = g ∧ (s.ends flip p).snd = x).card

omit [Fintype V] in
theorem count_by_green (flip : Bool) (pre : P → I) (greens : Finset I) (anchor : I → V)
    (hg : ∀ p ∈ s.paths, pre p ∈ greens) (ha : ∀ p ∈ s.paths, (s.ends flip p).fst = anchor (pre p))
    (u x : V) : (s.sourceCount flip (u,x) : ℝ) =
      ∑ g ∈ greens, if anchor g = u then (s.colorFiber flip pre g x : ℝ) else 0 := by
  let S := s.paths.filter fun p => (s.ends flip p).toProd = (u,x)
  have hp p (h : p ∈ S) := hg p (Finset.mem_filter.mp h).1
  calc
    _ = ∑ _p ∈ S, (1 : ℝ) := by simp [S,sourceCount]
    _ = ∑ g ∈ greens, ∑ _p ∈ S with pre _p = g, (1 : ℝ) := (Finset.sum_fiberwise_of_maps_to hp _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro g _
      by_cases hgu : anchor g = u
      · rw [if_pos hgu]
        have heq : S.filter (fun p => pre p = g) =
            s.paths.filter fun p => pre p = g ∧ (s.ends flip p).snd = x := by
          ext p
          simp only [S, Finset.mem_filter, Prod.ext_iff]
          constructor
          · rintro ⟨⟨hpath,_,hx⟩,hp⟩
            exact ⟨hpath,hp,hx⟩
          · rintro ⟨hpath,hp,hx⟩
            exact ⟨⟨hpath, (ha p hpath).trans ((congrArg anchor hp).trans hgu),hx⟩,hp⟩
        simp [heq,colorFiber]
      · rw [if_neg hgu]
        apply Finset.sum_eq_zero
        intro p h
        obtain ⟨hs,hpre⟩ := Finset.mem_filter.mp h
        obtain ⟨hpath,hpair⟩ := Finset.mem_filter.mp hs
        exact False.elim (hgu (((congrArg anchor hpre).symm.trans (ha p hpath).symm).trans
          (congrArg Prod.fst hpair)))

/-- Colored-fiber estimate used for the exceptional pairs and triples in
Section 6.4. Each red-green embedding contributes at most one missing main
term for each previously occupied neighbor and the relative fluctuation
at every other neighbor. -/
theorem colored_countDeviation_le (flip : Bool) (pre : P → I) (greens : Finset I)
    (anchor : I → V) (used : I → Finset V) {C τ : ℝ} (hC : 0 ≤ C) (hτ : 0 ≤ τ)
    (hg : ∀ p ∈ s.paths, pre p ∈ greens) (ha : ∀ p ∈ s.paths, (s.ends flip p).fst = anchor (pre p))
    (hbad : ∀ g ∈ greens, ∀ x ∈ used g, s.colorFiber flip pre g x = 0)
    (hclose : ∀ g ∈ greens, ∀ x ∈ G.neighborFinset (anchor g), x ∉ used g →
      |(s.colorFiber flip pre g x : ℝ) - C| ≤ τ*C) :
    s.countDeviation flip ≤
      2 * ∑ g ∈ greens, ((used g).card * C + G.degree (anchor g) * (τ*C)) := by
  let r := fun u : V => ∑ g ∈ greens, if anchor g = u then C else 0
  apply (s.countDeviation_le_reference flip r).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let err := fun (g : I) (x : V) => (if x ∈ used g then C else 0) + τ*C
  have hp (u x : V) (hx : x ∈ G.neighborFinset u) :
      |(s.sourceCount flip (u,x) : ℝ) - r u| ≤ ∑ g ∈ greens, if anchor g = u then err g x else 0 := by
    rw [s.count_by_green flip pre greens anchor hg ha, show r u = _ from rfl, ← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro g hgreen
    by_cases he : anchor g = u
    · simp only [he, if_true]
      by_cases hu : x ∈ used g
      · simp [err, hu, hbad g hgreen x hu, abs_of_nonneg hC, mul_nonneg hτ hC]
      · simpa [err, hu] using hclose g hgreen x (he ▸ hx) hu
    · simp [he]
  calc
    _ ≤ ∑ u : V, ∑ x ∈ G.neighborFinset u, ∑ g ∈ greens, if anchor g = u then err g x else 0 :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun x hx => hp u x hx
    _ = ∑ g ∈ greens, ∑ x ∈ G.neighborFinset (anchor g), err g x := by
      simp_rw [Finset.sum_comm (t := greens)]
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.sum_eq_single (anchor g)]
      · simp
      · intro u _ h
        simp [Ne.symm h]
      · simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro g _
      simp only [err, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
      apply add_le_add_left
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hC
      exact_mod_cast Finset.card_le_card (fun _ h => (Finset.mem_filter.mp h).2)

end
end FractionalTriangleDecomposition.Pinwheel.WheelFamily
