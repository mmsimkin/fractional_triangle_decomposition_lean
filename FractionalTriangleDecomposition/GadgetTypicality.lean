import FractionalTriangleDecomposition.RootedGadgets
import FractionalTriangleDecomposition.RootedLaw
import FractionalTriangleDecomposition.InitialEstimates

/-! # Applying the rooted extension law to the bowtie and pinwheel -/

namespace FractionalTriangleDecomposition

open Finset Filter
open scoped Classical
noncomputable section
namespace Gadget
variable {U V I : Type*} [Fintype U] [Fintype V] [Fintype I]
abbrev Copies (face : I → Finset U) (G : SimpleGraph V) :=
  {f : U ↪ V // ∀ i, G.IsNClique 3 ((face i).map f)}

theorem count_eq_copies (face : I → Finset U) (hthree : ∀ i, (face i).card = 3)
    (G : SimpleGraph V) {S : Finset U} (φ : S ↪ V) (hv : Rooted.RootValid (graph face) G φ) :
    Rooted.count (graph face) G φ = (Finset.univ.filter fun ψ : Copies face G =>
      ∀ j : S, ψ.val j.val = φ j).card := by
  rw [Rooted.count_eq_full _ _ _ hv]
  symm
  apply Finset.card_bij (fun ψ _ => ψ.val)
  · intro ψ hψ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hψ).2,
      (preserves_iff _ hthree _).mpr ψ.property⟩
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro f hf
    obtain ⟨hr,hG⟩ := (Finset.mem_filter.mp hf).2
    exact ⟨⟨f,(preserves_iff _ hthree _).mp hG⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩, rfl⟩

/-- A triangle can receive the three fixed root labels in exactly six orders.
For a fixed rooted graph this bounds copies taking the given face to it. -/
theorem fixed_face_count_le (face : I → Finset U) (hthree : ∀ i, (face i).card = 3)
    (G : SimpleGraph V) (i : I) (t : Triangle G) {K : ℝ}
    (hc : ∀ φ : ↥(face i) ↪ V, (Rooted.count (graph face) G φ : ℝ) ≤ K) :
    (((Finset.univ.filter fun ψ : Copies face G => (face i).map ψ.val = t.val).card : ℕ) : ℝ)
      ≤ 6*K := by
  let A := Finset.univ.filter fun ψ : Copies face G => (face i).map ψ.val = t.val
  let φ (j : ↥(face i) ≃ ↥t.val) : ↥(face i) ↪ V := j.toEmbedding.trans
    ⟨Subtype.val,Subtype.val_injective⟩
  let B (j : ↥(face i) ≃ ↥t.val) := Finset.univ.filter (fun ψ : Copies face G =>
    ∀ z : ↥(face i), ψ.val z.val = φ j z)
  have hB (j) : ((B j).card : ℝ) ≤ K := by
    have hv : Rooted.RootValid (graph face) G (φ j) := by
      intro x y hxy
      apply t.property.isClique (j x).property (j y).property
      intro he
      exact hxy.1 (congrArg Subtype.val (j.injective (Subtype.ext he)))
    simpa only [count_eq_copies face hthree G (φ j) hv] using hc (φ j)
  have hsub : A ⊆ Finset.univ.biUnion B := by
    intro ψ hψ
    have hface := (Finset.mem_filter.mp hψ).2
    let lift (z : ↥(face i)) : ↥t.val := ⟨ψ.val z.val, hface ▸ Finset.mem_map_of_mem _ z.property⟩
    have hinj : Function.Injective lift :=
      fun _ _ h => Subtype.ext (ψ.val.injective (congrArg Subtype.val h))
    have hsurj : Function.Surjective lift := by
      intro z
      have hmem : z.val ∈ (face i).map ψ.val := by rw [hface]; exact z.property
      obtain ⟨x,hx,he⟩ := Finset.mem_map.mp hmem
      exact ⟨⟨x,hx⟩, Subtype.ext he⟩
    let j := Equiv.ofBijective lift ⟨hinj,hsurj⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,fun _ => rfl⟩⟩
  have cT : Fintype.card ↥t.val = 3 := by simpa using t.property.card_eq
  have cI : Fintype.card ↥(face i) = 3 := by simpa using hthree i
  have cj : Fintype.card (↥(face i) ≃ ↥t.val) = 6 := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (cI.trans cT.symm) )]
    rw [cI]; decide
  calc
    _ ≤ ((Finset.univ.biUnion B).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ j, ((B j).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _j : ↥(face i) ≃ ↥t.val, K := Finset.sum_le_sum (fun j _ => hB j)
    _ = _ := by simp [cj]

/-- Sum the six assignments over all possible marked faces. -/
theorem support_count_le (face : I → Finset U) (hthree : ∀ i, (face i).card = 3)
    (G : SimpleGraph V) (t : Triangle G) (w : Copies face G → ℝ) {K : ℝ}
    (hs : ∀ ψ, w ψ ≠ 0 → ∃ i, (face i).map ψ.val = t.val)
    (hc : ∀ i (φ : ↥(face i) ↪ V), (Rooted.count (graph face) G φ : ℝ) ≤ K) :
    (∑ ψ, if w ψ = 0 then (0:ℝ) else 1) ≤ Fintype.card I * (6*K) := by
  calc
    _ ≤ ∑ ψ : Copies face G, ∑ i, if (face i).map ψ.val = t.val then (1:ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro ψ _
      split
      · positivity
      · rename_i h
        obtain ⟨j,hj⟩ := hs ψ h
        apply le_trans _ (Finset.single_le_sum (f := fun i => if (face i).map ψ.val = t.val then (1:ℝ) else 0)
          (fun _ _ => by positivity) (Finset.mem_univ j))
        simp [hj]
    _ ≤ _ := by
      rw [Finset.sum_comm]
      have hterm (i : I) : (∑ ψ : Copies face G, if (face i).map ψ.val = t.val then (1:ℝ) else 0) ≤ 6*K := by
        rw [← Finset.sum_filter]
        simpa using fixed_face_count_le face hthree G i t (hc i)
      simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ => 6*K) (fun i _ => hterm i)

end Gadget

end
end FractionalTriangleDecomposition
