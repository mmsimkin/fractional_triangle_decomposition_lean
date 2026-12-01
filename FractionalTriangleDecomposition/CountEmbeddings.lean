import FractionalTriangleDecomposition.RootedExtensions
import Mathlib.Tactic

/-! # Counting full graph embeddings with a valid root

If the root already preserves the edges it spans, Definition 2.1 counts the
labelled (non-induced) graph embeddings with the prescribed restriction.
-/

namespace FractionalTriangleDecomposition.Rooted

open Finset
open scoped Classical
noncomputable section
variable {U V : Type*} [Fintype U] [Fintype V]

def Preserves (H : SimpleGraph U) (G : SimpleGraph V) (f : U ↪ V) : Prop :=
  ∀ x y, H.Adj x y → G.Adj (f x) (f y)

def RootValid (H : SimpleGraph U) (G : SimpleGraph V) {S : Finset U} (φ : S ↪ V) : Prop :=
  ∀ x y : S, H.Adj x.val y.val → G.Adj (φ x) (φ y)

omit [Fintype U] [Fintype V] in
theorem embed_injective {S : Finset U} (φ : S ↪ V) : Function.Injective (embed φ) := by
  intro a b h
  apply DFunLike.ext
  intro x
  apply Subtype.ext
  have hx := congrArg (fun (f : U ↪ V) => f x.val) h
  change (if hu : x.val ∈ S then φ ⟨x.val,hu⟩ else (a ⟨x.val,hu⟩).val) =
    (if hu : x.val ∈ S then φ ⟨x.val,hu⟩ else (b ⟨x.val,hu⟩).val) at hx
  simpa [x.property] using hx

omit [Fintype V] in
theorem preserves_iff_imageEdges {H : SimpleGraph U} {G : SimpleGraph V} {S : Finset U} {φ : S ↪ V}
    (hv : RootValid H G φ) (c : Candidate φ) :
    Preserves H G (embed φ c) ↔ (imageEdges H φ c : Set (Sym2 V)) ⊆ G.edgeSet := by
  constructor
  · intro h e he
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨⟨x,y⟩,rfl⟩ := Sym2.mk_surjective k
    have he' : s(x,y) ∈ H.edgeFinset := (Finset.mem_filter.mp hk).1
    exact h x y ((H.mem_edgeSet).mp (H.mem_edgeFinset.mp he'))
  · intro h x y hxy
    by_cases hr : x ∈ S ∧ y ∈ S
    · have h' := hv ⟨x,hr.1⟩ ⟨y,hr.2⟩ hxy
      rw [← embed_root φ c ⟨x,hr.1⟩, ← embed_root φ c ⟨y,hr.2⟩] at h'
      exact h'
    · change s((embed φ c) x,(embed φ c) y) ∈ G.edgeSet
      apply h
      apply Finset.mem_map.mpr
      refine ⟨s(x,y), Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr hxy, ?_⟩, rfl⟩
      simpa [Sym2.toFinset_mk_eq, Finset.insert_subset_iff] using hr

/-- Reindex the rooted count by full injections; `valid` permits testing
the edges internal to the root as well. -/
theorem count_eq_full (H : SimpleGraph U) (G : SimpleGraph V) {S : Finset U} (φ : S ↪ V)
    (valid : RootValid H G φ) :
    count H G φ = (Finset.univ.filter fun f : U ↪ V =>
      (∀ x : S, f x.val = φ x) ∧ Preserves H G f).card := by
  unfold count
  apply Finset.card_bij (fun c _ => embed φ c)
  · intro c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, embed_root φ c,
      (preserves_iff_imageEdges valid c).mpr (Finset.mem_filter.mp hc).2⟩
  · intro c _ d _ heq
    exact embed_injective φ heq
  · intro f hf
    obtain ⟨hr, hg⟩ := (Finset.mem_filter.mp hf).2
    obtain ⟨c, hc⟩ := exists_candidate φ f hr
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (preserves_iff_imageEdges valid c).mp (hc ▸ hg)⟩, hc⟩

end
end FractionalTriangleDecomposition.Rooted
