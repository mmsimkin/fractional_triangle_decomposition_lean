import FractionalTriangleDecomposition.CountEmbeddings
import FractionalTriangleDecomposition.SingleGadgetCounts
import FractionalTriangleDecomposition.PatternGraph

/-! # Rooted counts of labelled gadgets

The graph on the labels is the union of the edges of its listed triangle
faces. This realizes both the bowtie and the wheel using Definition 2.1.
-/

namespace FractionalTriangleDecomposition
open Finset

namespace Gadget

def graph {U I : Type*} (face : I → Finset U) : SimpleGraph U where
  Adj x y := x ≠ y ∧ ∃ i, x ∈ face i ∧ y ∈ face i
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ h => h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance {U I : Type*} [DecidableEq U] [Fintype I] (face : I → Finset U) :
    DecidableRel (graph face).Adj := fun x y => inferInstanceAs (Decidable (x ≠ y ∧ ∃ i, x ∈ face i ∧ y ∈ face i))

theorem preserves_iff {U V I : Type*} {G : SimpleGraph V} (face : I → Finset U)
    (hthree : ∀ i, (face i).card = 3) (f : U ↪ V) :
    Rooted.Preserves (graph face) G f ↔ ∀ i, G.IsNClique 3 ((face i).map f) := by
  constructor
  · intro h i
    refine ⟨?_, (Finset.card_map _).trans (hthree i)⟩
    rintro _ hx _ hy hn
    obtain ⟨x,hx₀,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y,hy₀,rfl⟩ := Finset.mem_map.mp hy
    exact h x y ⟨fun hxy => hn (hxy ▸ rfl), i, hx₀, hy₀⟩
  · intro h x y hxy
    obtain ⟨hne,i,hx,hy⟩ := hxy
    exact (h i).isClique (Finset.mem_map_of_mem _ hx) (Finset.mem_map_of_mem _ hy) (f.injective.ne hne)

end Gadget

namespace Wheel

abbrev pattern := Gadget.graph face

theorem faces_three : ∀ i, (face i).card = 3 := by decide

/-- The face graph and the explicit edge list give the same simple graph. -/
theorem pattern_eq : pattern = RootedDensity.graph SingleGadgetDensity.wheelEnds := by
  ext x y
  change _ ↔ s(x,y) ∈ Set.range (RootedDensity.edgeLabel SingleGadgetDensity.wheelEnds) ∧ x ≠ y
  exact (by decide : ∀ x y, pattern.Adj x y ↔
    (∃ k, RootedDensity.edgeLabel SingleGadgetDensity.wheelEnds k = s(x,y)) ∧ x ≠ y) x y

theorem new_neighbors : ∀ i : Fin 8, i ≠ 7 → ∀ j ∈ fixedLabels i, pattern.Adj j (newEnd i) →
    j = oldEnd i ∨ j = 8 := by decide

theorem root_labels : ∀ i : Fin 8, (7 : Fin 9) ∈ fixedLabels i ∧ (0 : Fin 9) ∈ fixedLabels i := by decide

end Wheel

open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

namespace Pinwheel

theorem count_eq_copies {S : Finset (Fin 9)} (φ : S ↪ V) (hv : Rooted.RootValid Wheel.pattern G φ) :
    Rooted.count Wheel.pattern G φ = (Finset.univ.filter fun ψ : Pinwheel G =>
      ∀ j : S, ψ.val j.val = φ j).card := by
  rw [Rooted.count_eq_full _ _ _ hv]
  symm
  apply Finset.card_bij (fun ψ _ => ψ.val)
  · intro ψ hψ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hψ).2,
      (Gadget.preserves_iff _ Wheel.faces_three _).mpr ψ.property⟩
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro f hf
    obtain ⟨hr,hG⟩ := (Finset.mem_filter.mp hf).2
    exact ⟨⟨f,(Gadget.preserves_iff _ Wheel.faces_three _).mp hG⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩, rfl⟩

end Pinwheel
end
end FractionalTriangleDecomposition
