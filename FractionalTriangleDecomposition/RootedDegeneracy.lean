import FractionalTriangleDecomposition.RootedDerivatives

/-! # The degeneracy criterion, Definition 4.4 and Claim 4.5 -/

namespace FractionalTriangleDecomposition.Rooted

open Finset
open scoped Classical
noncomputable section

variable {U : Type*} [Fintype U]

/-- The neighbors of x that are already present when x is added in rank order. -/
def priorNeighbors (H : SimpleGraph U) (S : Finset U) (rank : U → ℕ) (x : U) :
    Finset U := H.neighborFinset x |>.filter (fun y => y ∈ S ∨ rank y < rank x)

/-- A rooted degeneracy ordering only has to order the non-root vertices. -/
def Degenerate (H : SimpleGraph U) (S : Finset U) (k : ℕ) : Prop :=
  ∃ rank : U → ℕ, Set.InjOn rank ((S : Set U)ᶜ) ∧
    ∀ x ∉ S, (priorNeighbors H S rank x).card ≤ k

/-- Charge every new edge to the endpoint introduced later. Restricting to
W can only decrease the number of earlier neighbors of each endpoint. -/
theorem density_of_degenerate {H : SimpleGraph U} {S : Finset U} {k : ℕ}
    (h : Degenerate H S k) : Density H S k := by
  obtain ⟨r,hinj,hk⟩ := h
  intro W hW
  let charge := fun x => (priorNeighbors H S r x).map (Sym2.mkEmbedding x)
  have hadj {x y : U} (hx : x ∈ W) (hxy : H.Adj x y) (hy : y ∈ S ∨ r y < r x) :
      s(x,y) ∈ W.biUnion charge := by
    exact mem_biUnion.mpr ⟨x,hx,mem_map.mpr ⟨y,mem_filter.mpr ⟨by simpa using hxy,hy⟩,rfl⟩⟩
  have hsub : H.edgeFinset.filter (fun e => e.toFinset ⊆ S ∪ W ∧ ¬ e.toFinset ⊆ S) ⊆
      W.biUnion charge := by
    intro e he
    obtain ⟨⟨x,y⟩, rfl⟩ := Sym2.mk_surjective e
    obtain ⟨had,he₁,he₂⟩ := mem_filter.mp he
    have hxy : H.Adj x y := SimpleGraph.mem_edgeFinset.mp had
    simp only [Function.uncurry_apply_pair, Sym2.toFinset_mk_eq, insert_subset_iff, singleton_subset_iff, mem_union] at he₁ he₂
    change s(x,y) ∈ W.biUnion charge
    by_cases hx : x ∈ S
    · have hy := he₁.2.resolve_left (fun hy => he₂ ⟨hx,hy⟩)
      rw [Sym2.eq_swap (a := x) (b := y)]
      exact hadj hy hxy.symm (Or.inl hx)
    · by_cases hy : y ∈ S
      · exact hadj (he₁.1.resolve_left hx) hxy (Or.inl hy)
      · rcases lt_trichotomy (r y) (r x) with hl | he | hl
        · exact hadj (he₁.1.resolve_left hx) hxy (Or.inr hl)
        · exact False.elim (hxy.ne (hinj hy hx he).symm)
        · rw [Sym2.eq_swap (a := x) (b := y)]
          exact hadj (he₁.2.resolve_left hy) hxy.symm (Or.inr hl)
  have hbound : (W.biUnion charge).card ≤ k*W.card := calc
    _ ≤ ∑ x ∈ W, (charge x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ W, k := sum_le_sum fun x hx => by
      rw [show (charge x).card = (priorNeighbors H S r x).card by simp [charge]]
      exact hk x (disjoint_left.mp hW hx)
    _ = _ := by simp [Nat.mul_comm]
  exact_mod_cast (card_le_card hsub).trans hbound

end
end FractionalTriangleDecomposition.Rooted
