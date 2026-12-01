import FractionalTriangleDecomposition.RootedGadgets
import FractionalTriangleDecomposition.LayerTypicality

/-! # The root sets for the bowtie and the wheel -/

namespace FractionalTriangleDecomposition
open Finset RootedDensity SingleGadgetDensity
namespace Bowtie
abbrev pattern := Gadget.graph bowtieFace
theorem faces_three : ∀ i, (bowtieFace i).card = 3 := by decide

theorem pattern_eq : pattern = RootedDensity.graph bowtieEnds := by
  ext x y
  change _ ↔ s(x,y) ∈ Set.range (edgeLabel bowtieEnds) ∧ x ≠ y
  exact (by decide : ∀ x y, pattern.Adj x y ↔ (∃ k, edgeLabel bowtieEnds k = s(x,y)) ∧ x ≠ y) x y
end Bowtie

namespace SingleGadgetDensity

private theorem simpleWheel : SimpleLabels wheelEnds := by decide
private theorem simpleBowtie : SimpleLabels bowtieEnds := by decide

open scoped Classical
noncomputable section

private theorem density_of_two_bound {U : Type*} [Fintype U] (H : SimpleGraph U) (S : Finset U)
    (h : ∀ W, Disjoint W S → (graphExtra H S W).card ≤ 2*W.card) : Rooted.Density H S 2 := by
  intro W hW
  have he : H.edgeFinset.filter (fun e => e.toFinset ⊆ S ∪ W ∧ ¬e.toFinset ⊆ S) =
      graphExtra H S W := by ext e; simp [graphExtra]
  rw [he]
  exact_mod_cast h W hW

theorem bowtie_density_root : Rooted.Density Bowtie.pattern bowtieRoots 2 := by
  apply density_of_two_bound
  intro W hW
  rw [Bowtie.pattern_eq, card_graphExtra _ simpleBowtie]
  exact bowtie_root_density W hW

theorem bowtie_density_face (i : Fin 4) : Rooted.Density Bowtie.pattern (bowtieFace i) 2 := by
  apply density_of_two_bound
  intro W hW
  rw [Bowtie.pattern_eq, card_graphExtra _ simpleBowtie]
  exact bowtie_face_density i W hW

theorem wheel_density_root : Rooted.Density Wheel.pattern Wheel.root (11/4) := by
  apply Rooted.density_of_quarter_bound
  intro W hW
  rw [Wheel.pattern_eq, card_graphExtra _ simpleWheel]
  exact wheel_root_density W hW

theorem wheel_density_face (i : Fin 8) : Rooted.Density Wheel.pattern (Wheel.face i) (11/4) := by
  apply Rooted.density_of_quarter_bound
  intro W hW
  rw [Wheel.pattern_eq, card_graphExtra _ simpleWheel]
  exact wheel_face_density i W hW

theorem card_rootedEdges {U E : Type*} [Fintype U] [Fintype E] [DecidableEq U]
    (ends : E → U × U) (h : SimpleLabels ends) (S : Finset U) :
    (Rooted.rootedEdges (graph ends) S).card = (extraEdges ends S Finset.univ).card := by
  rw [Rooted.rootedEdges_eq_graphExtra_univ, card_graphExtra _ h]

theorem bowtie_root_scale (n p : ℝ) : Rooted.scale Bowtie.pattern bowtieRoots n p = n^5*p^10 := by
  rw [Rooted.scale, Bowtie.pattern_eq, card_rootedEdges _ simpleBowtie]
  congr 1

theorem bowtie_face_scale (i : Fin 4) (n p : ℝ) :
    Rooted.scale Bowtie.pattern (bowtieFace i) n p = n^4*p^7 := by
  rw [Rooted.scale, Bowtie.pattern_eq, card_rootedEdges _ simpleBowtie, Bowtie.faces_three]
  fin_cases i <;> congr 1

theorem wheel_root_scale (n p : ℝ) : Rooted.scale Wheel.pattern Wheel.root n p = n^7*p^15 := by
  rw [Rooted.scale, Wheel.pattern_eq, card_rootedEdges _ simpleWheel]
  congr 1

theorem wheel_face_scale (i : Fin 8) (n p : ℝ) :
    Rooted.scale Wheel.pattern (Wheel.face i) n p = n^6*p^13 := by
  rw [Rooted.scale, Wheel.pattern_eq, card_rootedEdges _ simpleWheel, Wheel.faces_three]
  fin_cases i <;> congr 1

end
end SingleGadgetDensity
end FractionalTriangleDecomposition
