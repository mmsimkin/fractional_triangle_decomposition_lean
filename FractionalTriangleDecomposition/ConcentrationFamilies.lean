import FractionalTriangleDecomposition.ConcentrationParameters
import FractionalTriangleDecomposition.RootedLaw

/-! # Applying the Kim–Vu inequality to rooted copies

The external inequality is stated for polynomials of uniform Bernoulli
variables, with repeated monomials allowed and nonnegative coefficients.
Its formulation uses upper envelopes for the expected derivatives, as in
the proof of Corollary 4.3.
-/

namespace FractionalTriangleDecomposition.Rooted

open MeasureTheory Finset Filter Real
open scoped Classical Topology unitInterval
noncomputable section

/-- The Kim–Vu coefficient for degree at most k. -/
def kimVuCoefficient (k : ℕ) : ℝ := 8^k * sqrt k.factorial

/-- The homogeneous-parameter specialization of Theorem 4.2 used here.
The joint success probabilities identify independent Bernoulli variables.
If the mean and all derivative expectations are bounded by M, and the
positive-order derivatives by ρ² M, then √(EE') ≤ ρ M. -/
def KimVu : Prop :=
  ∀ {Ω J L : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J] [Fintype L]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Set J) (allowed : Set J)
    (p : I) (_ : ∀ A : Finset J, ↑A ⊆ allowed →
      MeasurableSet {ω | (A : Set J) ⊆ X ω} ∧ μ.real {ω | (A : Set J) ⊆ X ω} = (p:ℝ)^A.card)
    (edges : L → Finset J) (weight : L → ℝ) (k : ℕ)
    (_ : 1 ≤ k) (_ : ∀ i, ↑(edges i) ⊆ allowed ∧ (edges i).card ≤ k ∧ 0 ≤ weight i)
    (M ρ lambda : ℝ) (_ : 0 ≤ M) (_ : 0 ≤ ρ) (_ : ρ ≤ 1) (_ : 1 ≤ lambda)
    (_ : ∑ i, weight i * (p:ℝ)^(edges i).card ≤ M)
    (_ : ∀ A : Finset J, A.Nonempty → A.card ≤ k →
      (∑ i, if A ⊆ edges i then weight i * (p:ℝ)^((edges i).card-A.card) else 0) ≤ ρ^2*M),
    μ.real {ω | kimVuCoefficient k * M * ρ * lambda^k <
      |(∑ i, if (edges i : Set J) ⊆ X ω then weight i else 0) -
        (∑ i, weight i * (p:ℝ)^(edges i).card)|} ≤
      2*exp 2 * ((Fintype.card J:ℝ) + 1)^k * exp (-lambda)

variable {U V : Type} [Fintype U] [Fintype V] {S : Finset U}

/-- Counts of an arbitrary subfamily of candidates, including the full
family and the family meeting a distinguished vertex. -/
def familyCount (H : SimpleGraph U) (φ : S ↪ V) (C : Finset (Candidate φ))
    (G : SimpleGraph V) : ℕ :=
  (C.filter (fun c => (imageEdges H φ c : Set _) ⊆ G.edgeSet)).card

def familyMean (H : SimpleGraph U) {φ : S ↪ V}
    (C : Finset (Candidate φ)) (p : ℝ) : ℝ := C.card * p^(rootedEdges H S).card

theorem familyMean_le_scale (H : SimpleGraph U) {n : ℕ} {φ : S ↪ Fin n}
    (C : Finset (Candidate φ)) {p : ℝ} (hp : 0 ≤ p) :
    familyMean H C p ≤ scale H S n p := by
  unfold familyMean scale
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp _)
  have h : C.card ≤ (n-S.card).descFactorial (Fintype.card U-S.card) :=
    (card_le_univ C).trans_eq (by simpa using card_candidate φ)
  have hpow : C.card ≤ n^(Fintype.card U-S.card) := h.trans ((Nat.descFactorial_le_pow _ _).trans
    (Nat.pow_le_pow_left (Nat.sub_le n S.card) _))
  exact_mod_cast hpow

/-- Full candidate set for `none`, and extensions meeting v for `some v`. -/
def family (φ : S ↪ V) : Option V → Finset (Candidate φ)
  | none => univ
  | some v => univ.filter (fun c => v ∈ Set.range (embed φ c))

theorem familyCount_none (H : SimpleGraph U) (φ : S ↪ V) (G : SimpleGraph V) :
    familyCount H φ (family φ none) G = count H G φ := rfl

theorem familyCount_some (H : SimpleGraph U) (φ : S ↪ V) (G : SimpleGraph V) (v : V) :
    familyCount H φ (family φ (some v)) G = through H G φ v := by
  simp [familyCount, family, through, Finset.filter_filter, and_comm]

theorem familyMean_none (H : SimpleGraph U) (φ : S ↪ V) (p : ℝ) :
    familyMean H (family φ none) p =
      ((Fintype.card V - S.card).descFactorial (Fintype.card U - S.card) : ℝ) *
        p^(rootedEdges H S).card := by
  simp only [familyMean, family, card_univ, card_candidate]

/-- A uniform concentration event about exact means. -/
def FamilyConcentration (H : SimpleGraph U) (S : Finset U) (ε : ℝ) (p : ℕ → I) : Prop :=
  WithHighProbability p (fun n G => ∀ (φ : S ↪ Fin n) (v : Option (Fin n)),
    |(familyCount H φ (family φ v) G : ℝ) - familyMean H (family φ v) (p n)| ≤
      (n:ℝ)^(-ε/5) * scale H S n (p n))


end
end FractionalTriangleDecomposition.Rooted
