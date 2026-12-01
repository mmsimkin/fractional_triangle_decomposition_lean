import FractionalTriangleDecomposition.LayerTypicality

/-! # The red-to-green extension counts in Claim 5.17 -/

namespace FractionalTriangleDecomposition.LayerDensity

open RootedDensity Rooted Finset Filter
open scoped Classical unitInterval
noncomputable section

def greenDomain (i : Fin 6) := (colored i).red ∪ (colored i).green
abbrev GreenVertex (i : Fin 6) := ↥(greenDomain i)
def greenGraph (i : Fin 6) : SimpleGraph (GreenVertex i) :=
  (graph (colored i).ends).induce (greenDomain i : Set _)
def greenRoots (i : Fin 6) : Finset (GreenVertex i) :=
  univ.filter fun x => x.val ∈ (colored i).red

private theorem mem_extra_mk {V : Type*} [Fintype V] (H : SimpleGraph V) (S W : Finset V) (x y : V) :
    s(x,y) ∈ graphExtra H S W ↔ H.Adj x y ∧
      ((x ∈ S ∨ x ∈ W) ∧ (y ∈ S ∨ y ∈ W)) ∧ ¬(x ∈ S ∧ y ∈ S) := by
  simp [graphExtra, Sym2.toFinset_mk_eq, insert_subset_iff]

private theorem green_extra (i : Fin 6) (W : Finset (GreenVertex i)) :
    (graphExtra (greenGraph i) (greenRoots i) W).card ≤
      (graphExtra (graph (colored i).ends) (colored i).red
        (W.map (Function.Embedding.subtype _))).card := by
  let f : GreenVertex i ↪ Fin (colored i).order := Function.Embedding.subtype _
  apply card_le_card_of_injOn f.sym2Map _ f.sym2Map.injective.injOn
  intro e he
  obtain ⟨⟨x,y⟩,rfl⟩ := Sym2.mk_surjective e
  change s(x,y) ∈ graphExtra (greenGraph i) (greenRoots i) W at he
  change s(f x, f y) ∈ graphExtra (graph (colored i).ends) (colored i).red (W.map f)
  rw [mem_extra_mk] at he ⊢
  have hr (z : GreenVertex i) : z ∈ greenRoots i ↔ f z ∈ (colored i).red := by simp [greenRoots,f]
  have hm (z : GreenVertex i) : f z ∈ W.map f ↔ z ∈ W := mem_map' f
  exact ⟨he.1,⟨he.2.1.1.imp (hr _).mp (hm _).mpr,he.2.1.2.imp (hr _).mp (hm _).mpr⟩,
    fun h => he.2.2 ⟨(hr _).mpr h.1,(hr _).mpr h.2⟩⟩

theorem green_graph_density (i : Fin 6) : Density (greenGraph i) (greenRoots i) (11/4) := by
  apply density_of_quarter_bound
  intro W hW
  have hs : W.map (Function.Embedding.subtype _) ⊆ (colored i).green := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
    have hr : z.val ∉ (colored i).red := by
      intro hr
      exact disjoint_left.mp hW hz (mem_filter.mpr ⟨mem_univ _,hr⟩)
    exact (mem_union.mp z.property).resolve_left hr
  have h := green_density i _ hs
  rw [← card_graphExtra _ (simple_colored i)] at h
  have hc := (green_extra i W).trans h
  rw [Finset.card_map] at hc
  omega

/-- Red and green vertex embeddings, uniformly over the images of the two red vertices. -/
theorem colored_green_whp (law : ExtensionLaw) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (p : ℕ → I) (hp : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-(4/11:ℝ)+ε) ≤ (p n:ℝ)) :
    WithHighProbability p (fun n G => ∀ i : Fin 6, Typical (greenGraph i) (greenRoots i) G (p n) ε) := by
  apply WithHighProbability.forall_finite
  intro i
  apply law _ _ (11/4) ε (by norm_num) (green_graph_density i) hε hε' p
  convert hp using 3; norm_num

end
end FractionalTriangleDecomposition.LayerDensity
