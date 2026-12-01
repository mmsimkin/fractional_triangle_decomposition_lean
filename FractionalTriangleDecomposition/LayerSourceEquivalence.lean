import FractionalTriangleDecomposition.FixedSource
import FractionalTriangleDecomposition.SourceCounts

/-! # Generic double and triple sources are rooted extensions -/

namespace FractionalTriangleDecomposition.Pinwheel
open Finset WheelLabels RootedDensity LayerDensity

def doubleFour (i j : Fin 7) : Fin 4 → Fin 17 :=
  four ((second i).old (first.old 0)) ((second i).old (first.old 2))
    ((second i).wheel (j.castSucc+1).castSucc) ((second i).wheel j.castSucc.castSucc)

def tripleFour (j k : Fin 7) : Fin 4 → Fin 24 :=
  four ((third j).old ((second 0).old (first.old 0))) ((third j).old ((second 0).old (first.old 2)))
    ((third j).wheel (k.castSucc+1).castSucc) ((third j).wheel k.castSucc.castSucc)

set_option maxRecDepth 10000 in
private theorem double_labels : ∀ (i : Fin 6) (j : Fin 7), genericPair (i.val+1) (j.val+1) = true →
    (∀ x y, doubleFour i.castSucc j x = doubleFour i.castSucc j y → x=y) ∧
    doubleRoots (i.val+1) (j.val+1) = Finset.univ.image (doubleFour i.castSucc j) ∧
    (∀ x y, s(doubleFour i.castSucc j x,doubleFour i.castSucc j y) ∈ doubleEdges i.castSucc →
      s(x,y) = s((0:Fin 4),1) ∨ s(x,y) = s((2:Fin 4),3)) := by decide +kernel

set_option maxRecDepth 10000 in
private theorem triple_labels : ∀ (j k : Fin 7), genericTriple (j.val+1) (k.val+1) = true →
    (∀ x y, tripleFour j k x = tripleFour j k y → x=y) ∧
    tripleRoots (j.val+1) (k.val+1) = univ.image (tripleFour j k) ∧
    (∀ x y, s(tripleFour j k x,tripleFour j k y) ∈ tripleEdges j →
      s(x,y) = s((0:Fin 4),1) ∨ s(x,y) = s((2:Fin 4),3)) := by decide +kernel

open scoped Classical
noncomputable section
set_option maxHeartbeats 200000
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Fix distinct receiving and source darts in `W(i)`. Their four labels
give one ordered rooted map in (6.18). Exchanging the source dart gives
the second map appearing there for an unordered edge. -/
theorem double_source_count (a b : G.Dart) (hd : Disjoint ({a.fst,a.snd}:Finset V) {b.fst,b.snd})
    (i : Fin 6) (j : Fin 7) (h : genericPair (i.val+1) (j.val+1) = true) :
    ∃ φ : ↥(doubleRoots (i.val+1) (j.val+1)) ↪ V,
      (((initialFan a).child i.castSucc true).child j true).sourceCount false b.toProd =
      Rooted.count (graph (doubleEnds (i.val+1))) G φ := by
  obtain ⟨hinj,hroot,hedges⟩ := double_labels i j h
  let l : Fin 4 ↪ Fin 17 := ⟨doubleFour i.castSucc j,fun _ _ => hinj _ _⟩
  have hn : ∀ k, ((doubleEnds (i.val+1)) k).1 ≠ ((doubleEnds (i.val+1)) k).2 :=
    (by decide : ∀ z : Fin 6, ∀ k : Fin 33, ((doubleEnds (z.val+1)) k).1 ≠ ((doubleEnds (z.val+1)) k).2) i
  exact fixedSource_count (doubleModel a i.castSucc j) (doubleEnds (i.val+1)) (double_eq_labels i.castSucc) hn l rfl (doubleRoots (i.val+1) (j.val+1))
    (by rw [hroot]; ext x; simp only [Finset.mem_image,Finset.mem_map]; rfl) hedges b hd

/-- The corresponding identification for the third wheel, with all 24
vertices injectively embedded. -/
theorem triple_source_count (a b : G.Dart) (hd : Disjoint ({a.fst,a.snd}:Finset V) {b.fst,b.snd})
    (j k : Fin 7) (h : genericTriple (j.val+1) (k.val+1) = true) :
    ∃ φ : ↥(tripleRoots (j.val+1) (k.val+1)) ↪ V,
      ((((initialFan a).child 0 true).child j true).child k true).sourceCount false b.toProd =
      Rooted.count (graph (tripleEnds (j.val+1))) G φ := by
  obtain ⟨hinj,hroot,hedges⟩ := triple_labels j k h
  let l : Fin 4 ↪ Fin 24 := ⟨tripleFour j k,fun _ _ => hinj _ _⟩
  have hn : ∀ x, ((tripleEnds (j.val+1)) x).1 ≠ ((tripleEnds (j.val+1)) x).2 :=
    (by decide : ∀ z : Fin 7, ∀ x : Fin 48, ((tripleEnds (z.val+1)) x).1 ≠ ((tripleEnds (z.val+1)) x).2) j
  exact fixedSource_count (tripleModel a j k) (tripleEnds (j.val+1)) (triple_eq_labels j) hn l rfl (tripleRoots (j.val+1) (k.val+1))
    (by rw [hroot]; ext x; simp only [Finset.mem_image,Finset.mem_map]; rfl) hedges b hd

private theorem deviation_from_counts {P : Type _} {s : WheelFamily G P} (a : G.Dart) {M η : ℝ}
    (hM : 0 ≤ M) (hη : 0 ≤ η) (hsmall : η ≤ 1/4) (hdeg : ∀ u, 2 ≤ η*G.degree u)
    (hfree : ∀ b : G.Dart, Disjoint ({a.fst,a.snd}:Finset V) {b.fst,b.snd} →
      |(s.sourceCount false b.toProd : ℝ)-M| ≤ η*M)
    (hclose : ∀ x y : V, x ∈ ({a.fst,a.snd}:Finset V) ∨ y ∈ ({a.fst,a.snd}:Finset V) →
      s.sourceCount false (x,y) = 0) :
    s.countDeviation false ≤ 8*η*s.paths.card := by
  apply s.countDeviation_disjoint_relative false {a.fst,a.snd} hM hη hsmall _ _ hclose
  · intro u
    apply le_trans _ (hdeg u)
    exact_mod_cast (Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset u))).trans
      (Finset.card_le_two (a := a.fst) (b := a.snd))
  · intro x hx y hy hxy
    apply hfree (⟨(x,y),hxy⟩ : G.Dart)
    apply Finset.disjoint_left.mpr
    intro z hz hmem
    simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact hx hz
    · exact hy hz

theorem double_deviation_of_rooted_counts (a : G.Dart) (i : Fin 6) (j : Fin 7)
    (h : genericPair (i.val+1) (j.val+1) = true) {M η : ℝ} (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hsmall : η ≤ 1/4) (hdeg : ∀ u, 2 ≤ η*G.degree u)
    (hc : ∀ φ : ↥(doubleRoots (i.val+1) (j.val+1)) ↪ V,
      |(Rooted.count (graph (doubleEnds (i.val+1))) G φ : ℝ)-M| ≤ η*M) :
    let s := ((initialFan a).child i.castSucc true).child j true
    s.countDeviation false ≤ 8*η*s.paths.card := by
  apply deviation_from_counts a hM hη hsmall hdeg
  · intro b hd
    obtain ⟨φ, he⟩ := double_source_count a b hd i j h
    rw [he]; exact hc φ
  · exact sourceCount_zero_touching (doubleModel a i.castSucc j)
      (fun _ _ => (double_labels i j h).1 _ _)

theorem triple_deviation_of_rooted_counts (a : G.Dart) (j k : Fin 7)
    (h : genericTriple (j.val+1) (k.val+1) = true) {M η : ℝ} (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hsmall : η ≤ 1/4) (hdeg : ∀ u, 2 ≤ η*G.degree u)
    (hc : ∀ φ : ↥(tripleRoots (j.val+1) (k.val+1)) ↪ V,
      |(Rooted.count (graph (tripleEnds (j.val+1))) G φ : ℝ)-M| ≤ η*M) :
    let s := (((initialFan a).child 0 true).child j true).child k true
    s.countDeviation false ≤ 8*η*s.paths.card := by
  apply deviation_from_counts a hM hη hsmall hdeg
  · intro b hd
    obtain ⟨φ, he⟩ := triple_source_count a b hd j k h
    rw [he]; exact hc φ
  · exact sourceCount_zero_touching (tripleModel a j k)
      (fun _ _ => (triple_labels j k h).1 _ _)

end
end FractionalTriangleDecomposition.Pinwheel
