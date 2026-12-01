import FractionalTriangleDecomposition.RandomGraph
import FractionalTriangleDecomposition.RootedDerivatives

/-! # The statement of the rooted extension law, Corollary 4.3 -/

namespace FractionalTriangleDecomposition.Rooted

open Filter
open scoped Classical unitInterval
noncomputable section

variable {U V : Type*} [Fintype U] [Fintype V]

def scale (H : SimpleGraph U) (S : Finset U) (n p : ℝ) : ℝ :=
  n^(Fintype.card U - S.card) * p^(rootedEdges H S).card

/-- Labelled extensions whose image contains the prescribed vertex. -/
def through (H : SimpleGraph U) (G : SimpleGraph V) {S : Finset U} (φ : S ↪ V) (v : V) : ℕ :=
  (Finset.univ.filter (fun c : Candidate φ =>
    (imageEdges H φ c : Set _) ⊆ G.edgeSet ∧ v ∈ Set.range (embed φ c))).card

structure Typical (H : SimpleGraph U) (S : Finset U) (G : SimpleGraph V) (p ε : ℝ) : Prop where
  counts (φ : S ↪ V) :
    |(count H G φ : ℝ) - scale H S (Fintype.card V) p| ≤
      (Fintype.card V : ℝ)^(-ε/6) * scale H S (Fintype.card V) p
  avoidance (φ : S ↪ V) (v : V) (hv : v ∉ Set.range φ) :
    (through H G φ v : ℝ) ≤ (Fintype.card V : ℝ)^(-ε/7) * count H G φ

/-- Corollary 4.3 at every finite pattern in the base universe.
Any labelled pattern in this project has its vertex type in this universe. -/
def ExtensionLaw : Prop :=
  ∀ {U : Type} [Fintype U] (H : SimpleGraph U) (S : Finset U) (α ε : ℝ),
    0 < α → Density H S α → 0 < ε → ε < 1 → ∀ p : ℕ → I,
    (∀ᶠ n : ℕ in atTop, (n:ℝ)^(-1/α+ε) ≤ (p n:ℝ)) →
    WithHighProbability p (fun n G => Typical H S G (p n) ε)

end
end FractionalTriangleDecomposition.Rooted
