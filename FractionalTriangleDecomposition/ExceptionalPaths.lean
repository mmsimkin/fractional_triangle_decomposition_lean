import FractionalTriangleDecomposition.ColoredPaths

/-! # The six exceptional source positions

For each colored pattern the orange vertex is the free endpoint of the
source edge. The certificates check the orientation, the marking of the
root pair and the unique orange neighbor for Figures 6–11.
-/

namespace FractionalTriangleDecomposition.Pinwheel
open Finset WheelLabels LayerDensity RootedDensity Rooted

private theorem color_checks : ∀ k : Fin 6,
    (colored k).anchor ∈ greenDomain k ∧ (colored k).orange ∉ greenDomain k ∧
    (greenDomain k).card ≤ 7 ∧
    ∀ y ∈ greenDomain k, (∃ b, edgeLabel (colored k).ends b = s(y,(colored k).orange)) →
      y = (colored k).anchor := by decide +kernel

private def rootLabel (k : Fin 6) (j : Fin 10) : Fin (colored k).order :=
  ⟨j,lt_of_lt_of_le j.isLt ((by decide : ∀ k : Fin 6, 10 ≤ (colored k).order) k)⟩

private theorem root_checks : ∀ k : Fin 6, rootLabel k 7 ∈ greenDomain k ∧
    rootLabel k 9 ∈ greenDomain k := by decide +kernel

private theorem first_eq_labels : firstEdges = Finset.univ.image (edgeLabel (colored 5).ends) := by
  change firstEdges = Finset.univ.image (fun k : Fin 18 =>
    s(Fin.ofNat 10 (endpoints 1 0 k).1,Fin.ofNat 10 (endpoints 1 0 k).2))
  decide +kernel

open scoped Classical
noncomputable section
universe u
variable {V P : Type u} [Fintype V] {G : SimpleGraph V}

abbrev WithinColoredBound (s : WheelFamily G P) (τ : ℝ) : Prop :=
  min (s.countDeviation false) (s.countDeviation true) ≤ 16*τ*s.paths.card

private theorem from_model (k : Fin 6) {s : WheelFamily G P} {a : G.Dart}
    {u v t h : Fin (colored k).order} {E : Finset (Sym2 (Fin (colored k).order))}
    (M : PathModel s _ (Anchored a E u v) t h)
    (hE : E = Finset.univ.image (edgeLabel (colored k).ends))
    (hu : u ∈ greenDomain k) (hv : v ∈ greenDomain k) (flip : Bool)
    (hdir : (if flip then (h,t) else (t,h)) = ((colored k).anchor,(colored k).orange))
    {p ε τ : ℝ} (hp : 0 ≤ p) (hτ : 0 ≤ τ) (hsmall : τ ≤ 1/2)
    (herr : (Fintype.card V : ℝ)^(-ε/6) ≤ τ) (hdeg : ∀ z, 7 ≤ τ*(G.degree z : ℝ))
    (ht : Typical (graph (colored k).ends) (colored k).fixed G p ε) :
    WithinColoredBound s τ := by
  let H := graph (colored k).ends
  have equiv (f : Fin (colored k).order ↪ V) : Anchored a E u v f ↔
      f u = a.fst ∧ f v = a.snd ∧ Preserves H G f := by
    rw [Anchored,hE,mapsEdges_labels_iff _ (simple_colored k).1]
  have M' := M.changeValid equiv
  let C := scale H (colored k).fixed (Fintype.card V) p
  have hC : 0 ≤ C := by dsimp [C,scale]; positivity
  refine colored_model_deviation M' (greenDomain k) (colored k).anchor (colored k).orange
    hu hv (color_checks k).1 (color_checks k).2.1 ?_ flip hdir hC hτ hsmall ?_ ?_
  · intro y hy hadj
    have he : s(y,(colored k).orange) ∈ H.edgeSet := hadj
    change s(y,(colored k).orange) ∈ (SimpleGraph.fromEdgeSet _).edgeSet at he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at he
    exact (color_checks k).2.2.2 y hy he.1
  · intro z
    exact (Nat.cast_le.mpr (color_checks k).2.2.1).trans (hdeg z)
  · intro φ
    exact (ht.counts φ).trans (mul_le_mul_of_nonneg_right herr hC)

/-- All six colored cases in the order H₁,…,H₆ of Definition 5.16. Indices
of `WheelFamily.child` are zero-based. -/
theorem exceptional_deviations {p ε τ : ℝ} (hp : 0 ≤ p) (hτ : 0 ≤ τ) (hsmall : τ ≤ 1/2)
    (herr : (Fintype.card V : ℝ)^(-ε/6) ≤ τ) (hdeg : ∀ z, 7 ≤ τ*(G.degree z : ℝ))
    (ht : ∀ k : Fin 6, Typical (graph (colored k).ends) (colored k).fixed G p ε)
    (a : G.Dart) :
    WithinColoredBound (((initialFan a).child 1 true).child 0 true) τ ∧
    WithinColoredBound (((initialFan a).child 5 true).child 6 true) τ ∧
    WithinColoredBound (((initialFan a).child 0 true).child 0 true) τ ∧
    WithinColoredBound ((((initialFan a).child 0 true).child 1 true).child 0 true) τ ∧
    WithinColoredBound ((((initialFan a).child 0 true).child 6 true).child 6 true) τ ∧
    WithinColoredBound ((initialFan a).child 6 true) τ := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact from_model 0 (doubleModel a 1 0) (double_eq_labels 1)
      (root_checks 0).1
      (root_checks 0).2
      true (by decide) hp hτ hsmall herr hdeg (ht 0)
  · exact from_model 1 (doubleModel a 5 6) (double_eq_labels 5)
      (root_checks 1).1
      (root_checks 1).2
      false (by decide) hp hτ hsmall herr hdeg (ht 1)
  · exact from_model 2 (doubleModel a 0 0) (double_eq_labels 0)
      (root_checks 2).1
      (root_checks 2).2
      true (by decide) hp hτ hsmall herr hdeg (ht 2)
  · exact from_model 3 (tripleModel a 1 0) (triple_eq_labels 1)
      (root_checks 3).1
      (root_checks 3).2
      true (by decide) hp hτ hsmall herr hdeg (ht 3)
  · exact from_model 4 (tripleModel a 6 6) (triple_eq_labels 6)
      (root_checks 4).1
      (root_checks 4).2
      false (by decide) hp hτ hsmall herr hdeg (ht 4)
  · exact from_model 5 (firstModel a 6) first_eq_labels
      (root_checks 5).1
      (root_checks 5).2
      false (by decide) hp hτ hsmall herr hdeg (ht 5)

end
end FractionalTriangleDecomposition.Pinwheel
