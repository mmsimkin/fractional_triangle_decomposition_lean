import FractionalTriangleDecomposition.PrefixExtensions

/-! # Uniform estimates for one-wheel prefixes

The lower bound on completions in Claim 5.8(8) also gives the upper bound on
the number of extendible prefixes: partition all wheels on the receiving edge
by prefix and by the next common neighbor.
-/

namespace FractionalTriangleDecomposition

open Finset RootedDensity SingleGadgetDensity
namespace Wheel

def expanded (i : Fin 8) := insert (newEnd i) (fixedLabels i)

private theorem sparse_extensions : ∀ i : Fin 7,
    (((Finset.univ \ expanded i.castSucc).powerset).filter fun W =>
      11*W.card < 4*(extraEdges wheelEnds (expanded i.castSucc) W).card) = ∅ := by decide +kernel

open scoped Classical in
theorem expanded_density (i : Fin 7) : Rooted.Density pattern (expanded i.castSucc) (11/4) := by
  apply Rooted.density_of_quarter_bound
  intro W hW
  rw [pattern_eq,card_graphExtra _ (by decide : SimpleLabels wheelEnds)]
  by_contra! hbad
  have hs : W ⊆ Finset.univ \ expanded i.castSucc :=
    fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,Finset.disjoint_left.mp hW hx⟩
  have hh : W ∈ ((Finset.univ \ expanded i.castSucc).powerset.filter fun W =>
      11*W.card < 4*(extraEdges wheelEnds (expanded i.castSucc) W).card) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,hbad⟩
  rw [sparse_extensions i] at hh
  exact Finset.notMem_empty _ hh

open scoped Classical in
theorem expanded_scale (i : Fin 7) (n p : ℝ) :
    Rooted.scale pattern (expanded i.castSucc) n p =
      n^(6-depth i.castSucc)*p^(13-2*depth i.castSucc) := by
  rw [Rooted.scale, pattern_eq, card_rootedEdges _ (by decide : SimpleLabels wheelEnds)]
  fin_cases i <;> congr 1

end Wheel

open scoped Classical
noncomputable section
namespace Pinwheel

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Count every full extension once. -/
theorem sum_completion_counts (e : Edge G) {i : Fin 8} (hi : i ≠ 7) :
    ((copiesOver G e).card : ℝ) = ∑ ρ ∈ prefixes e i, ∑ x ∈ candidates (G := G) i ρ,
      ((completions e i ρ x).card : ℝ) := by
  have hh := sum_source_by_prefix (fun _ : Edge G => (1:ℝ)) e i hi
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using hh.trans (by
    apply Finset.sum_congr rfl
    intro ρ _
    apply Finset.sum_congr rfl
    intro x hx
    have ha : G.Adj (baseVertex ρ) x := (Set.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1 :
      x ∈ G.commonNeighbors (baseVertex ρ) (centerVertex ρ)).1
    simp [discrepancyAt,ha])

theorem oneWheelCounts_of_completions {m d η : ℝ} (hm : 0 ≤ m) (hd : 48 ≤ d)
    (hη : η ≤ 1/8)
    (hroot : ∀ e, |((copiesOver G e).card : ℝ)-m| ≤ η*m)
    (hcodeg : ∀ u v, G.Adj u v → 7/8*d ≤ ((commonVertices (G := G) u v).card : ℝ) ∧
      ((commonVertices (G := G) u v).card : ℝ) ≤ 2*d)
    (hext : ∀ (e : Edge G) (i : Fin 8), i ≠ 7 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ ρ ∈ prefixes e i, ∀ x ∈ candidates (G := G) i ρ,
        |((completions e i ρ x).card : ℝ) - C| ≤ η*C) :
    OneWheelCounts G m d η := by
  refine ⟨hroot, fun u v huv => (hcodeg u v huv).2, ?_⟩
  intro e i hi
  obtain ⟨C,hC,hclose⟩ := hext e i hi
  refine ⟨C,hC,?_,hclose⟩
  have hm' : ((copiesOver G e).card : ℝ) ≤ (9/8)*m := by
    linarith [(abs_le.mp (hroot e)).2,mul_le_mul_of_nonneg_right hη hm]
  have hinner (ρ) (hρ : ρ ∈ prefixes e i) : (3/4*d)*(7/8*C) ≤
      ∑ x ∈ candidates (G := G) i ρ, ((completions e i ρ x).card : ℝ) := by
    obtain ⟨ψ,_,hψ⟩ := Finset.mem_image.mp hρ
    have hgeo := hcodeg _ _ (restrict_adj ψ i)
    rw [hψ] at hgeo
    have hnum : ((Finset.univ.image ρ).card : ℝ) ≤ 6 := by
      exact_mod_cast (Finset.card_image_le.trans (by simpa using Wheel.fixed_card_le i) :
        (Finset.univ.image ρ).card ≤ 6)
    have hsub : ((commonVertices (G := G) (baseVertex ρ) (centerVertex ρ)).card : ℝ) ≤
        (candidates (G := G) i ρ).card + ((Finset.univ.image ρ).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card_sdiff_add_card (t := Finset.univ.image ρ)
        (s := commonVertices (G := G) (baseVertex ρ) (centerVertex ρ)))
    calc
      _ ≤ ((candidates (G := G) i ρ).card : ℝ) * (7/8*C) :=
        mul_le_mul_of_nonneg_right (by linarith [hgeo.1]) (by positivity)
      _ = ∑ _x ∈ candidates (G := G) i ρ, 7/8*C := by simp
      _ ≤ _ := Finset.sum_le_sum (fun x hx => by
        linarith [(abs_le.mp (hclose ρ hρ x hx)).1, mul_le_mul_of_nonneg_right hη hC])
  have htotal := Finset.sum_le_sum hinner
  rw [Finset.sum_const, nsmul_eq_mul, ← sum_completion_counts e hi] at htotal
  apply (le_div_iff₀ (by linarith : 0 < d)).mpr
  nlinarith [htotal.trans hm']

end Pinwheel
end
end FractionalTriangleDecomposition
