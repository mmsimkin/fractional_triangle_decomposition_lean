import FractionalTriangleDecomposition.LayerSourceEquivalence
import FractionalTriangleDecomposition.LayerTypicality
import FractionalTriangleDecomposition.FanCostBound

/-! # The case partition in Claim 6.3

Definitions 5.10 and 5.14 classify the source edges. The six colored cases
are ordered as Figures 6–11. The other leaves use the four-root extension
counts for the double and triple wheels.
-/

namespace FractionalTriangleDecomposition.Pinwheel
open LayerDensity Rooted
open scoped Classical
noncomputable section
universe u
variable {V P : Type u} [Fintype V] {G : SimpleGraph V}

abbrev LeafControlled (s : WheelFamily G P) (θ : ℝ) : Prop :=
  min (s.countDeviation false) (s.countDeviation true) ≤ θ*(s.paths.card:ℝ)

/-- Bounds on the source counts in the six exceptional configurations, in
the same order as the paper's graphs H₁,…,H₆. -/
structure ColoredLeaves (a : G.Dart) (θ : ℝ) : Prop where
  h1 : LeafControlled (((initialFan a).child 1 true).child 0 true) θ
  h2 : LeafControlled (((initialFan a).child 5 true).child 6 true) θ
  h3 : LeafControlled (((initialFan a).child 0 true).child 0 true) θ
  h4 : LeafControlled ((((initialFan a).child 0 true).child 1 true).child 0 true) θ
  h5 : LeafControlled ((((initialFan a).child 0 true).child 6 true).child 6 true) θ
  h6 : LeafControlled ((initialFan a).child 6 true) θ

private theorem pair_cases : ∀ (i : Fin 6) (j : Fin 7),
    ¬ (i.castSucc = 0 ∧ (j = 1 ∨ j = 6)) →
      genericPair (i.val+1) (j.val+1) = true ∨ (i=1 ∧ j=0) ∨ (i=5 ∧ j=6) ∨ (i=0 ∧ j=0) := by
  decide

private theorem triple_cases : ∀ j k : Fin 7, j = 1 ∨ j = 6 →
    genericTriple (j.val+1) (k.val+1) = true ∨ (j=1 ∧ k=0) ∨ (j=6 ∧ k=6) := by decide

theorem allLeaves_controlled (a : G.Dart) {M₂ M₃ τ θ : ℝ} (h₂ : 0 ≤ M₂) (h₃ : 0 ≤ M₃)
    (hτ : 0 ≤ τ) (hsmall : τ ≤ 1/4) (hθ : 8*τ ≤ θ) (hdeg : ∀ u, 2 ≤ τ*G.degree u)
    (hdbl : ∀ (x : Pairs) (φ : pairRoots x ↪ V), |(count (pairGraph x) G φ : ℝ)-M₂| ≤ τ*M₂)
    (htrp : ∀ (x : Triples) (φ : lastRoots x ↪ V), |(count (tripleGraph x) G φ : ℝ)-M₃| ≤ τ*M₃)
    (colored : ColoredLeaves a θ) :
    (LayerShape.split LayerShape.fanSubtree).LeavesControlled (initialFan a) θ := by
  have of_count {Q : Type u} (s : WheelFamily G Q) (h : s.countDeviation false ≤ 8*τ*s.paths.card) :
      LeafControlled s θ :=
    (min_le_left _ _).trans (h.trans (mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg _)))
  intro i
  by_cases hi : i = 6
  · subst i
    simpa only [LayerShape.fanSubtree,if_true,LayerShape.LeavesControlled] using colored.h6
  · obtain ⟨r,rfl⟩ : ∃ r : Fin 6, i = r.castSucc := by
      have : i.val < 6 := by apply Nat.lt_of_le_of_ne (by omega); intro hv; exact hi (Fin.ext hv)
      exact ⟨⟨i.val,this⟩,rfl⟩
    simp only [LayerShape.fanSubtree,if_neg hi,LayerShape.LeavesControlled]
    intro j
    split_ifs with hexc
    · obtain ⟨hr,hj⟩ := hexc
      have hr₀ : r = 0 := Fin.ext (congrArg (fun z : Fin 7 => z.val) hr)
      subst r
      intro k
      rcases triple_cases j k hj with hg | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact of_count _ (triple_deviation_of_rooted_counts a j k hg h₃ hτ hsmall hdeg (htrp ⟨(j,k),hg⟩))
      · exact colored.h4
      · exact colored.h5
    · rcases pair_cases r j hexc with hg | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact of_count _ (double_deviation_of_rooted_counts a r j hg h₂ hτ hsmall hdeg (hdbl ⟨(r,j),hg⟩))
      · exact colored.h1
      · exact colored.h2
      · exact colored.h3

end
end FractionalTriangleDecomposition.Pinwheel
