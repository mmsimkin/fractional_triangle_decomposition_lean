import FractionalTriangleDecomposition.OneWheelEstimate
import FractionalTriangleDecomposition.Bowtie
import FractionalTriangleDecomposition.RootedDensity

/-! # Finite rooted-density checks in Claims 5.3, 5.6, and 5.8

The vertex labels agree with the bowtie and pinwheel weightings. With at most
nine vertices it suffices to enumerate the subsets of available new vertices.
All checks use kernel reduction.
-/

namespace FractionalTriangleDecomposition
namespace SingleGadgetDensity
open Finset RootedDensity

def bowtieEnds (i : Fin 10) : Fin 7 × Fin 7 :=
  ![(0,2), (0,3), (2,3), (1,4), (1,5), (4,5), (6,2), (6,3), (6,4), (6,5)] i

def wheelEnds (i : Fin 16) : Fin 9 × Fin 9 :=
  if h : i.val < 8 then
    let j : Fin 8 := ⟨i.val,h⟩
    (j.castSucc,(j+1).castSucc)
  else (8, ⟨i.val-8, by omega⟩)

def bowtieRoots : Finset (Fin 7) := {0,1}

/-- Definition 5.7. -/
def qLabels (t : ℕ) : Finset (Fin 9) :=
  univ.filter fun x => x = 8 ∨ x = 7 ∨ x.val < t

/-- A failing set of new vertices in a prescribed host subset. -/
private def failures {V E : Type*} [Fintype E] [DecidableEq V]
    (ends : E → V × V) (S allowed : Finset V) (num den : ℕ) :=
  (allowed \ S).powerset.filter fun W => num*W.card < den*(extraEdges ends S W).card

private theorem density_of_check {V E : Type*} [Fintype E] [DecidableEq V]
    (ends : E → V × V) (S allowed : Finset V) (num den : ℕ) (W : Finset V)
    (hW : W ⊆ allowed) (hdis : Disjoint W S)
    (h : failures ends S allowed num den = ∅) :
    den*(extraEdges ends S W).card ≤ num*W.card := by
  by_contra! hbad
  have hsub : W ⊆ allowed \ S := fun x hx =>
    Finset.mem_sdiff.mpr ⟨hW hx, Finset.disjoint_left.mp hdis hx⟩
  have hmem : W ∈ failures ends S allowed num den :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub,hbad⟩
  simp [h] at hmem

set_option maxRecDepth 8192 in
private theorem bowtie_checks :
    failures bowtieEnds bowtieRoots univ 2 1 = ∅ ∧
    ∀ i : Fin 4, failures bowtieEnds (bowtieFace i) univ 2 1 = ∅ := by decide +kernel

theorem bowtie_root_density (W : Finset (Fin 7)) (h : Disjoint W bowtieRoots) :
    (extraEdges bowtieEnds bowtieRoots W).card ≤ 2*W.card := by
  simpa using density_of_check _ _ univ _ _ W (subset_univ _) h bowtie_checks.1

theorem bowtie_face_density (i : Fin 4) (W : Finset (Fin 7)) (h : Disjoint W (bowtieFace i)) :
    (extraEdges bowtieEnds (bowtieFace i) W).card ≤ 2*W.card := by
  simpa using density_of_check _ _ univ _ _ W (subset_univ _) h (bowtie_checks.2 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem wheel_checks :
    failures wheelEnds Wheel.root univ 11 4 = ∅ ∧
    (∀ i : Fin 8, failures wheelEnds (Wheel.face i) univ 11 4 = ∅) ∧
    (∀ t : Fin 5, failures wheelEnds (qLabels (t.val+1)) univ 11 4 = ∅) ∧
    (∀ t : Fin 6, failures wheelEnds Wheel.root (qLabels (t.val+1)) 11 4 = ∅) := by decide +kernel

theorem wheel_root_density (W : Finset (Fin 9)) (h : Disjoint W Wheel.root) :
    4*(extraEdges wheelEnds Wheel.root W).card ≤ 11*W.card :=
  density_of_check _ _ univ _ _ W (subset_univ _) h wheel_checks.1

theorem wheel_face_density (i : Fin 8) (W : Finset (Fin 9)) (h : Disjoint W (Wheel.face i)) :
    4*(extraEdges wheelEnds (Wheel.face i) W).card ≤ 11*W.card :=
  density_of_check _ _ univ _ _ W (subset_univ _) h (wheel_checks.2.1 i)

theorem wheel_q_density (t : Fin 5) (W : Finset (Fin 9)) (h : Disjoint W (qLabels (t.val+1))) :
    4*(extraEdges wheelEnds (qLabels (t.val+1)) W).card ≤ 11*W.card :=
  density_of_check _ _ univ _ _ W (subset_univ _) h (wheel_checks.2.2.1 t)

theorem q_root_density (t : Fin 6) (W : Finset (Fin 9)) (h : Disjoint W Wheel.root)
    (hw : W ⊆ qLabels (t.val+1)) :
    4*(extraEdges wheelEnds Wheel.root W).card ≤ 11*W.card :=
  density_of_check _ _ _ _ _ W hw h (wheel_checks.2.2.2 t)

end SingleGadgetDensity
end FractionalTriangleDecomposition
