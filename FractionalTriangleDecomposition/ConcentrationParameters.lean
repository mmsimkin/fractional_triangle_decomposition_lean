import FractionalTriangleDecomposition.RootedDerivatives
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Error estimates for the Kim–Vu application in Corollary 4.3 -/

namespace FractionalTriangleDecomposition.Rooted

open Finset Filter Real
open scoped Classical Topology
noncomputable section

/-- The factor gained by forcing at least one edge. -/
private theorem forcing_gain {n p α ε : ℝ} {a t : ℕ}
    (hn : 1 ≤ n) (hα : 0 < α) (hε : 0 ≤ ε) (ha : 0 < a)
    (hd : (a:ℝ) ≤ α*t) (hp : n^(-1/α+ε) ≤ p) :
    n^ε ≤ n^t * p^a := by
  have hn₀ : 0 < n := by linarith
  have he : ε ≤ (t:ℝ)+(-1/α+ε)*(a:ℝ) := by
    have h₁ : (a:ℝ)/α ≤ t := (div_le_iff₀ hα).mpr (by linarith)
    have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
    nlinarith [mul_nonneg hε (sub_nonneg.mpr ha'), show (-1/α)*(a:ℝ) = -(a/α) by ring]
  calc
    _ ≤ n ^ ((t:ℝ)+(-1/α+ε)*(a:ℝ)) := rpow_le_rpow_of_exponent_le hn he
    _ = n^t * (n^(-1/α+ε))^a := by
      rw [rpow_add hn₀, rpow_mul hn₀.le, rpow_natCast, rpow_natCast]
    _ ≤ _ := by gcongr

variable {U : Type*} [Fintype U] {S : Finset U}

/-- A bound uniform in the root map, all nonempty derivatives, and n. -/
theorem derivative_relative {H : SimpleGraph U} {α ε : ℝ} (hα : 0 < α) (hε : 0 ≤ ε)
    (hd : Density H S α) {n : ℕ} (hn : 1 ≤ n) (φ : S ↪ Fin n)
    {p : ℝ} (hp : (n:ℝ)^(-1/α+ε) ≤ p) (A : Finset (Sym2 (Fin n))) (hA : A.Nonempty) :
    derivativeMean H φ p A ≤
      ((Fintype.card U + 1 : ℕ) : ℝ) ^ Fintype.card U *
        (n:ℝ)^(-ε) * ((n:ℝ)^(Fintype.card U - S.card) * p^(rootedEdges H S).card) := by
  let m := Fintype.card U - S.card
  let t := (newVertices φ A).card
  let k := (rootedEdges H S).card
  let a := A.card
  let C : ℝ := ((Fintype.card U + 1 : ℕ) : ℝ) ^ Fintype.card U
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp₀ : 0 < p := (rpow_pos_of_pos hn₀ _).trans_le hp
  by_cases hs : ∃ c : Candidate φ, A ⊆ imageEdges H φ c
  · obtain ⟨c,hc⟩ := hs
    have htk : t ≤ m := by
      have hcover := hits_newVertices H φ c hc
      have h₃ : t ≤ Fintype.card {u : U // u ∉ S} := by
        change (newVertices φ A).card ≤ _
        rw [← Fintype.card_range c, ← Fintype.card_coe (newVertices φ A)]
        exact Fintype.card_le_of_injective (Set.inclusion hcover) (Set.inclusion_injective _)
      change t ≤ Fintype.card ((S : Set U)ᶜ : Set U) at h₃
      rw [Fintype.card_compl_set] at h₃
      simpa [m] using h₃
    have hak : a ≤ k := by simpa [imageEdges, a, k] using card_le_card hc
    have hgain := forcing_gain (by exact_mod_cast hn : (1:ℝ) ≤ n) hα hε
      (card_pos.mpr hA) (density_on_support hd φ c A hc) hp
    change (n:ℝ)^ε ≤ (n:ℝ)^t * p^a at hgain
    have hC : (m.descFactorial t : ℝ) ≤ C := by
      dsimp [C]
      exact_mod_cast (Nat.descFactorial_le_pow _ _).trans
        (Nat.pow_le_pow_left (show m ≤ Fintype.card U+1 by dsimp [m]; omega) _ |>.trans
          (Nat.pow_le_pow_right (by omega) (show t ≤ Fintype.card U by dsimp [m] at htk; omega)))
    have h₁ := derivativeMean_le H φ hp₀.le A
    simp only [Fintype.card_fin] at h₁
    change derivativeMean H φ p A ≤ _ * _ ^ (m-t) * p^(k-a) at h₁
    calc
      _ ≤ _ := h₁
      _ ≤ C * (n:ℝ)^(m-t)*p^(k-a) := by
        gcongr
        · exact_mod_cast Nat.sub_le n S.card
      _ ≤ C * (n:ℝ)^(-ε) * ((n:ℝ)^m*p^k) := by
        rw [rpow_neg hn₀.le, ← div_eq_mul_inv, div_mul_eq_mul_div,
          le_div_iff₀ (rpow_pos_of_pos hn₀ _)]
        calc
          _ ≤ C * (n:ℝ)^(m-t) * p^(k-a) * ((n:ℝ)^t * p^a) := by gcongr
          _ = _ := by
            rw [show C * (n:ℝ)^(m-t) * p^(k-a) * ((n:ℝ)^t * p^a) =
              C*((n:ℝ)^(m-t)*(n:ℝ)^t)*(p^(k-a)*p^a) by ring,
              ← pow_add, ← pow_add, Nat.sub_add_cancel htk, Nat.sub_add_cancel hak]
            ring
  · push Not at hs
    simp [derivativeMean, hs]
    positivity

end
end FractionalTriangleDecomposition.Rooted
