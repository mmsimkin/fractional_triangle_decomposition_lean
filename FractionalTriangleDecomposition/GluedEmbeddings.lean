import FractionalTriangleDecomposition.CollisionBounds
import FractionalTriangleDecomposition.CountEmbeddings

/-! # Gluing an injective pinwheel to an ordered pair

Old and new vertices coincide exactly at the two prescribed roots. This
identifies the injective children in (6.15) and (6.21) with embeddings of
the glued pattern.
-/

namespace FractionalTriangleDecomposition.Pinwheel
open Finset
open scoped Classical
noncomputable section

variable {U W V : Type*}

/-- Two pieces cover the new label set and intersect at the roots `7,0`. -/
structure WheelGluing (U W : Type*) where
  old : U ↪ W
  wheel : Fin 9 ↪ W
  tail : U
  head : U
  joinTail : old tail = wheel 7
  joinHead : old head = wheel 0
  overlap : ∀ x j, old x = wheel j → j = 7 ∨ j = 0
  cover : ∀ y, (∃ x, old x = y) ∨ ∃ j, wheel j = y

namespace WheelGluing
variable (g : WheelGluing U W)

def assemble (f : U → V) (ψ : Fin 9 → V) (y : W) : V :=
  if h : ∃ x, g.old x = y then f h.choose else ψ ((g.cover y).resolve_left h).choose

theorem assemble_old (f : U → V) (ψ : Fin 9 → V) (x : U) :
    g.assemble f ψ (g.old x) = f x := by
  have h : ∃ x', g.old x' = g.old x := ⟨x,rfl⟩
  rw [assemble, dif_pos h]
  exact congrArg f (g.old.injective h.choose_spec)

theorem assemble_wheel (f : U → V) (ψ : Fin 9 → V)
    (ht : f g.tail = ψ 7) (hh : f g.head = ψ 0) (j : Fin 9) :
    g.assemble f ψ (g.wheel j) = ψ j := by
  by_cases hol : ∃ x, g.old x = g.wheel j
  · obtain ⟨x,h⟩ := hol
    rw [← h, g.assemble_old]
    rcases g.overlap x j h with rfl | rfl
    · exact (congrArg f (g.old.injective (h.trans g.joinTail.symm))).trans ht
    · exact (congrArg f (g.old.injective (h.trans g.joinHead.symm))).trans hh
  · rw [assemble, dif_neg hol]
    exact congrArg ψ (g.wheel.injective ((g.cover _).resolve_left hol).choose_spec)

variable [Fintype U]

theorem host_overlap (f : U ↪ V) (ψ : Fin 9 ↪ V)
    (ht : f g.tail = ψ 7) (hh : f g.head = ψ 0)
    (hf : Disjoint ((univ.image f) \ {f g.tail, f g.head}) (univ.image ψ))
    {x : U} {j : Fin 9} (h : f x = ψ j) : g.old x = g.wheel j := by
  have hj : f x = f g.tail ∨ f x = f g.head := by
    by_contra! hn
    have hmem : f x ∈ (univ.image f) \ {f g.tail, f g.head} := by
      apply Finset.mem_sdiff.mpr
      simp [hn.1, hn.2]
    exact Finset.disjoint_left.mp hf hmem (h ▸ Finset.mem_image_of_mem ψ (Finset.mem_univ j))
  rcases hj with h' | h'
  · have hx := f.injective h'
    have hj := ψ.injective (h.symm.trans (h'.trans ht))
    simpa [hx,hj] using g.joinTail
  · have hx := f.injective h'
    have hj := ψ.injective (h.symm.trans (h'.trans hh))
    simpa [hx,hj] using g.joinHead

/-- The injective embedding on all labels of the glued graph. -/
def glue (f : U ↪ V) (ψ : Fin 9 ↪ V) (ht : f g.tail = ψ 7) (hh : f g.head = ψ 0)
    (hf : Disjoint ((univ.image f) \ {f g.tail, f g.head}) (univ.image ψ)) : W ↪ V where
  toFun := g.assemble f ψ
  inj' x y h := by
    rcases g.cover x with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> rcases g.cover y with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · simp only [assemble_old] at h
      exact congrArg g.old (f.injective h)
    · rw [assemble_old, assemble_wheel _ _ _ ht hh] at h
      exact g.host_overlap f ψ ht hh hf h
    · rw [assemble_old, assemble_wheel _ _ _ ht hh] at h
      exact (g.host_overlap f ψ ht hh hf h.symm).symm
    · simp only [assemble_wheel _ _ _ ht hh] at h
      exact congrArg g.wheel (ψ.injective h)

theorem fresh_restrictions (f : W ↪ V) :
    Disjoint ((univ.image (g.old.trans f)) \ {f (g.old g.tail), f (g.old g.head)})
      (univ.image (g.wheel.trans f)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨hx, hnot⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hy
  have he := f.injective hj.symm
  apply hnot
  rcases g.overlap u j he with rfl | rfl
  · exact Finset.mem_insert.mpr (Or.inl (congrArg f (he.trans g.joinTail.symm)))
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
      (congrArg f (he.trans g.joinHead.symm))))

end WheelGluing
end
end FractionalTriangleDecomposition.Pinwheel
