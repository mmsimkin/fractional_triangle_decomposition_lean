import FractionalTriangleDecomposition.GadgetPatterns

/-! # Identifying the completion of an extended prefix with a rooted count -/

namespace FractionalTriangleDecomposition
open Finset
open scoped Classical
noncomputable section

namespace Rooted

variable {U V : Type*} [DecidableEq U] {S : Finset U}

/-- Extend an injective root map by one fresh vertex and image. -/
def addRoot (φ : S ↪ V) (j : U) (x : V) (hx : x ∉ Set.range φ) : ↥(insert j S) ↪ V where
  toFun a := if h : a.val ∈ S then φ ⟨a.val,h⟩ else x
  inj' a b hab := by
    have ha := (Finset.mem_insert.mp a.property)
    have hb := (Finset.mem_insert.mp b.property)
    dsimp only at hab
    split at hab <;> split at hab
    · exact Subtype.ext (congrArg (fun z : ↥S => z.val) (φ.injective hab))
    · exact False.elim (hx ⟨_,hab⟩)
    · exact False.elim (hx ⟨_,hab.symm⟩)
    · apply Subtype.ext
      grind

theorem addRoot_agree (φ : S ↪ V) {j : U} (hj : j ∉ S) (x : V) (hx : x ∉ Set.range φ)
    (f : U ↪ V) :
    (∀ a : ↥(insert j S), f a.val = addRoot φ j x hx a) ↔
      (∀ a : S, f a.val = φ a) ∧ f j = x := by
  have val (a : ↥(insert j S)) :
      addRoot φ j x hx a = if h : a.val ∈ S then φ ⟨a.val,h⟩ else x := rfl
  constructor
  · intro h
    refine ⟨fun a => ?_,?_⟩
    · simpa [val,a.property] using h ⟨a.val,Finset.mem_insert_of_mem a.property⟩
    · simpa [val,hj] using h ⟨j,by simp⟩
  · rintro ⟨h,hjval⟩ a
    rw [val]
    split
    · rename_i ha
      exact h ⟨_,ha⟩
    · rename_i ha
      rw [(Finset.mem_insert.mp a.property).resolve_right ha,hjval]

theorem addRoot_valid {H : SimpleGraph U} {G : SimpleGraph V} (φ : S ↪ V)
    {j : U} (x : V) (hx : x ∉ Set.range φ) (hv : RootValid H G φ)
    (hnew : ∀ a : S, H.Adj a.val j → G.Adj (φ a) x) :
    RootValid H G (addRoot φ j x hx) := by
  intro a b hab
  change G.Adj (if h : a.val ∈ S then φ ⟨a.val,h⟩ else x)
    (if h : b.val ∈ S then φ ⟨b.val,h⟩ else x)
  split <;> rename_i ha <;> split <;> rename_i hb
  · exact hv _ _ hab
  · apply hnew
    simpa only [(Finset.mem_insert.mp b.property).resolve_right hb] using hab
  · apply SimpleGraph.Adj.symm
    apply hnew
    simpa only [(Finset.mem_insert.mp a.property).resolve_right ha] using hab.symm
  · exact (hab.ne (((Finset.mem_insert.mp a.property).resolve_right ha).trans
      ((Finset.mem_insert.mp b.property).resolve_right hb).symm)).elim

end Rooted

namespace Pinwheel
open Wheel
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private def prefixEmbedding (i : Fin 8) (ψ : Pinwheel G) : ↥(fixedLabels i) ↪ V :=
  ⟨restrictLabels i ψ, fun _ _ h => Subtype.ext (ψ.val.injective h)⟩

private theorem unused_image {i : Fin 8} (ψ : Pinwheel G) {x : V}
    (hx : x ∈ candidates (G := G) i (restrictLabels i ψ)) : x ∉ Set.range (prefixEmbedding i ψ) := by
  rintro ⟨a,ha⟩
  exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,ha⟩)

/-- Every orange extension in the one-wheel estimate is exactly `X(W₈,G,S,φ)`
with `S` the prefix augmented by the new vertex. -/
theorem completions_eq_rooted (e : Edge G) (i : Fin 8) (hi : i ≠ 7)
    (ρ : PartialWheel V i) (hρ : ρ ∈ prefixes e i) (x : V) (hx : x ∈ candidates (G := G) i ρ) :
    ∃ φ : ↥(insert (newEnd i) (fixedLabels i)) ↪ V,
      (completions e i ρ x).card = Rooted.count pattern G φ := by
  obtain ⟨ψ,hψ,rfl⟩ := Finset.mem_image.mp hρ
  let φ := prefixEmbedding i ψ
  let f := Rooted.addRoot φ (newEnd i) x (unused_image ψ hx)
  have hvalid : Rooted.RootValid pattern G φ := by
    intro a b hab
    exact (Gadget.preserves_iff _ faces_three _).mpr ψ.property a.val b.val hab
  have hf : Rooted.RootValid pattern G f := by
    apply Rooted.addRoot_valid _ _ _ hvalid
    intro a ha
    have hpair : G.Adj (ψ.val (oldEnd i)) x ∧ G.Adj (ψ.val 8) x :=
      (Set.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1 :
        x ∈ G.commonNeighbors (baseVertex (restrictLabels i ψ)) (centerVertex (restrictLabels i ψ)))
    change G.Adj (ψ.val a.val) x
    obtain h | h := new_neighbors i hi a.val a.property ha
    · rw [h]; exact hpair.1
    · rw [h]; exact hpair.2
  refine ⟨f,?_⟩
  rw [count_eq_copies f hf]
  congr 1
  ext ξ
  rw [Finset.mem_filter, Rooted.addRoot_agree φ (new_fresh i hi) x _ ξ.val]
  simp only [Finset.mem_univ, true_and, completions, extensions, Finset.mem_filter]
  change ((ξ ∈ copiesOver G e ∧ restrictLabels i ξ = restrictLabels i ψ) ∧ _) ↔
    (∀ j : ↥(fixedLabels i), restrictLabels i ξ j = restrictLabels i ψ j) ∧ _
  constructor
  · rintro ⟨⟨_,he⟩,hx'⟩
    exact ⟨congrFun he,hx'⟩
  · rintro ⟨he,hx'⟩
    refine ⟨⟨?_,funext he⟩,hx'⟩
    rw [mem_copiesOver] at hψ ⊢
    have h0 := he ⟨0,(root_labels i).2⟩
    have h7 := he ⟨7,(root_labels i).1⟩
    change ξ.val 0 = ψ.val 0 at h0
    change ξ.val 7 = ψ.val 7 at h7
    simpa only [rootVertices,root,Finset.map_insert,Finset.map_singleton,h0,h7] using hψ

end Pinwheel
end
end FractionalTriangleDecomposition
