import FractionalTriangleDecomposition.Pinwheel

/-! # Re-rooting the octagonal pinwheel

Only the perimeter edges carry nonzero signed weight. Reflection of a labelled
wheel interchanges a chosen perimeter edge with the root and gives the exact
receiving-edge expansion used in equations (6.10)–(6.12).
-/

namespace FractionalTriangleDecomposition
open Finset
open scoped BigOperators
namespace Wheel

def rim (i : Fin 8) : Finset (Fin 9) := {i.castSucc, (i + 1).castSucc}

theorem rim_seven : rim 7 = root := by decide

theorem rim_injective : Function.Injective rim := by
  change ∀ ⦃i j : Fin 8⦄, rim i = rim j → i = j
  decide

private theorem edge_pair :
    ∀ x y : Fin 9, x ≠ y →
      (∑ i : Fin 8, if ({x, y} : Finset _) ⊆ face i then sign i else 0) =
        ∑ i : Fin 8, if rim i = {x, y} then sign i else 0 := by decide

theorem edge_total (e : Finset (Fin 9)) (he : e.card = 2) :
    (∑ i : Fin 8, if e ⊆ face i then sign i else 0) =
      ∑ i : Fin 8, if rim i = e then sign i else 0 := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he
  exact edge_pair x y hxy

/-- The reflection fixing the centre and taking `wⱼ` to `wᵢ₋ⱼ`. -/
def reflectVertex (i : Fin 8) (x : Fin 9) : Fin 9 :=
  if h : x.val < 8 then (i - ⟨x.val, h⟩).castSucc else 8

private theorem reflect_twice : ∀ i x, reflectVertex i (reflectVertex i x) = x := by decide

def reflection (i : Fin 8) : Equiv.Perm (Fin 9) where
  toFun := reflectVertex i
  invFun := reflectVertex i
  left_inv := reflect_twice i
  right_inv := reflect_twice i

theorem reflect_face : ∀ i j, (face j).map (reflection i).toEmbedding = face (i-j-1) := by decide

theorem reflect_rim : ∀ i j, (rim j).map (reflection i).toEmbedding = rim (i-j-1) := by decide

theorem reflect_seven : ∀ i : Fin 8, i-7-1 = i := by decide

theorem reflect_self : ∀ i : Fin 8, i-i-1 = 7 := by decide

end Wheel

open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V}
namespace Pinwheel

theorem edge_ext {e f : Edge G} (h : e.val.toFinset = f.val.toFinset) : e = f := by
  apply Subtype.ext
  exact Sym2.ext fun x => by simp only [← Sym2.mem_toFinset, h]

def rimEdge (ψ : Pinwheel G) (i : Fin 8) : Edge G :=
  ⟨s(ψ.val i.castSucc, ψ.val (i + 1).castSucc), by
    apply (ψ.property i).isClique
    · simp [Wheel.face]
    · simp [Wheel.face]
    · exact ψ.val.injective.ne ((by decide : ∀ j : Fin 8, j.castSucc ≠ (j + 1).castSucc) i)⟩

theorem rimEdge_vertices (ψ : Pinwheel G) (i : Fin 8) :
    (ψ.rimEdge i).val.toFinset = (Wheel.rim i).map ψ.val := by
  simp [rimEdge, Wheel.rim, Sym2.toFinset_mk_eq]

theorem rimEdge_eq_iff (ψ : Pinwheel G) (i : Fin 8) (e : Edge G) :
    ψ.rimEdge i = e ↔ (Wheel.rim i).map ψ.val = e.val.toFinset := by
  rw [← rimEdge_vertices]
  exact ⟨fun h => h ▸ rfl, edge_ext⟩

theorem rimEdge_injective (ψ : Pinwheel G) : Function.Injective ψ.rimEdge := by
  intro i j h
  apply Wheel.rim_injective
  apply Finset.map_injective ψ.val
  simpa only [← rimEdge_vertices] using congrArg (fun f : Edge G => f.val.toFinset) h

/-- Relabel a copy by the reflection interchanging rim positions `i` and `7`. -/
def reflected (ψ : Pinwheel G) (i : Fin 8) : Pinwheel G :=
  ⟨(Wheel.reflection i).toEmbedding.trans ψ.val, fun j => by
    rw [← Finset.map_map, Wheel.reflect_face]
    exact ψ.property _⟩

theorem reflected_twice (ψ : Pinwheel G) (i : Fin 8) : (ψ.reflected i).reflected i = ψ := by
  apply Subtype.ext
  ext x
  change ψ.val ((Wheel.reflection i).symm ((Wheel.reflection i) x)) = _
  simp

def reflectEquiv (i : Fin 8) : Equiv.Perm (Pinwheel G) where
  toFun ψ := ψ.reflected i
  invFun ψ := ψ.reflected i
  left_inv ψ := reflected_twice ψ i
  right_inv ψ := reflected_twice ψ i

theorem rimEdge_reflected (ψ : Pinwheel G) (i j : Fin 8) :
    (ψ.reflected i).rimEdge j = ψ.rimEdge (i-j-1) := by
  apply edge_ext
  rw [rimEdge_vertices, rimEdge_vertices]
  change (Wheel.rim j).map ((Wheel.reflection i).toEmbedding.trans ψ.val) = _
  rw [← Finset.map_map, Wheel.reflect_rim]

variable [Fintype V]

theorem mem_copiesOver_iff (e : Edge G) (ψ : Pinwheel G) :
    ψ ∈ copiesOver G e ↔ ψ.rimEdge 7 = e := by
  rw [mem_copiesOver, rimEdge_eq_iff, Wheel.rim_seven, rootVertices]

theorem edge_total (ψ : Pinwheel G) (e : Edge G) :
    (∑ t ∈ incidentTriangles G e, ψ.weight t) =
      ∑ i : Fin 8, if ψ.rimEdge i = e then (Wheel.sign i : ℝ) else 0 := by
  rw [sum_weight]
  simp only [mem_incidentTriangles, triangle, rimEdge_eq_iff]
  by_cases h : ∃ s : Finset (Fin 9), e.val.toFinset = s.map ψ.val
  · obtain ⟨s, hs⟩ := h
    have hcard := Sym2.card_toFinset_of_not_isDiag e.val (G.not_isDiag_of_mem_edgeSet e.property)
    rw [hs, Finset.card_map] at hcard
    simp only [hs, Finset.map_subset_map, Finset.map_inj]
    exact_mod_cast Wheel.edge_total s hcard
  · have hsub (i : Fin 8) : ¬e.val.toFinset ⊆ (Wheel.face i).map ψ.val := by
      intro hs
      obtain ⟨s, _, h'⟩ := Finset.subset_map_iff.mp hs
      exact h ⟨s, h'⟩
    have hne (i : Fin 8) : (Wheel.rim i).map ψ.val ≠ e.val.toFinset :=
      fun h' => h ⟨_, h'.symm⟩
    simp [hsub, hne]

/-- Reversal of the two marked rim edges is a bijection, including when the
orientation of either root is reversed. -/
theorem exchange_roots (e f : Edge G) (i : Fin 8) (a : ℝ) :
    (∑ ψ ∈ copiesOver G f, if ψ.rimEdge i = e then a else 0) =
      ∑ ψ ∈ copiesOver G e, if ψ.rimEdge i = f then a else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_equiv (reflectEquiv i)
  · intro ψ
    simp only [Finset.mem_filter, mem_copiesOver_iff]
    change (_ ∧ _) ↔ (ψ.reflected i).rimEdge 7 = e ∧ (ψ.reflected i).rimEdge i = f
    rw [rimEdge_reflected, rimEdge_reflected, Wheel.reflect_seven, Wheel.reflect_self]
    exact and_comm
  · intro ψ hψ
    rfl

private theorem source_contribution (e f : Edge G) (a : ℝ) :
    a * (∑ t ∈ incidentTriangles G e, averaged G f t) =
      ∑ i : Fin 8, (Wheel.sign i : ℝ) *
        ∑ ψ ∈ copiesOver G e, if ψ.rimEdge i = f then a / (copiesOver G f).card else 0 := by
  unfold averaged
  rw [EdgeAdjustment.sum_average, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
  simp_rw [edge_total, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [mul_ite, mul_zero]
  rw [← exchange_roots e f i]
  apply Finset.sum_congr rfl
  intro ψ _
  split <;> simp_all
  ring

private theorem rim_source_sum (e : Edge G) (ψ : Pinwheel G) (hψ : ψ ∈ copiesOver G e)
    (δ : Edge G → ℝ) (i : Fin 8) :
    (∑ f ∈ Finset.univ.erase e, if ψ.rimEdge i = f then δ f / (copiesOver G f).card else 0) =
      if i ≠ 7 then δ (ψ.rimEdge i) / (copiesOver G (ψ.rimEdge i)).card else 0 := by
  have h (j : Fin 8) : ψ.rimEdge j = e ↔ j = 7 := by
    rw [← (mem_copiesOver_iff e ψ).mp hψ, ψ.rimEdge_injective.eq_iff]
  simp [h]

/-- Exact signed receiving-edge expansion. Replacing the individual counts
in its denominators by the common main term gives the main sum of (6.11). -/
theorem discrepancy_adjust_receiving (w : Triangle G → ℝ) (e : Edge G)
    (hne : (copiesOver G e).Nonempty) :
    EdgeAdjustment.discrepancy (incidentTriangles G) (adjust G w) e =
      -∑ i ∈ Finset.univ.erase (7 : Fin 8), (Wheel.sign i : ℝ) *
        ∑ ψ ∈ copiesOver G e,
          EdgeAdjustment.discrepancy (incidentTriangles G) w (ψ.rimEdge i) /
            (copiesOver G (ψ.rimEdge i)).card := by
  rw [discrepancy_adjust G w e hne]
  congr 1
  simp_rw [source_contribution e]
  rw [Finset.sum_comm]
  classical
  let δ := EdgeAdjustment.discrepancy (incidentTriangles G) w
  calc
    _ = ∑ i : Fin 8, (Wheel.sign i : ℝ) * ∑ ψ ∈ copiesOver G e,
          if i ≠ 7 then δ (ψ.rimEdge i) / (copiesOver G (ψ.rimEdge i)).card else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ψ hψ => rim_source_sum e ψ hψ δ i
    _ = _ := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (7 : Fin 8))]
      simp only [ne_self_iff_false, ↓reduceIte, Finset.sum_const_zero, mul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro i hi
      simp [Finset.ne_of_mem_erase hi, δ]

/-- Equation (6.11), with an explicit absolute error for replacing all the
reciprocals by the same main term. The error includes exactly seven source
positions per labelled wheel. -/
theorem discrepancy_adjust_approx (w : Triangle G → ℝ) (e : Edge G)
    (hne : (copiesOver G e).Nonempty) {D u η : ℝ}
    (hδ : ∀ f, |EdgeAdjustment.discrepancy (incidentTriangles G) w f| ≤ D)
    (hcount : ∀ f, |((copiesOver G f).card : ℝ)⁻¹ - u| ≤ η) :
    let δ := EdgeAdjustment.discrepancy (incidentTriangles G) w
    |EdgeAdjustment.discrepancy (incidentTriangles G) (adjust G w) e +
      ∑ i ∈ Finset.univ.erase (7 : Fin 8), (Wheel.sign i : ℝ) *
        (u * ∑ ψ ∈ copiesOver G e, δ (ψ.rimEdge i))| ≤
      7 * (copiesOver G e).card * (D * η) := by
  dsimp only
  rw [discrepancy_adjust_receiving w e hne, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  let δ := EdgeAdjustment.discrepancy (incidentTriangles G) w
  have localBound (i : Fin 8) :
      |(Wheel.sign i : ℝ) * (u * ∑ ψ ∈ copiesOver G e, δ (ψ.rimEdge i)) -
       (Wheel.sign i : ℝ) * (∑ ψ ∈ copiesOver G e,
          δ (ψ.rimEdge i) / (copiesOver G (ψ.rimEdge i)).card)| ≤
        (copiesOver G e).card * (D * η) := by
    rw [← mul_sub, abs_mul, Wheel.abs_sign, one_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have term (ψ : Pinwheel G) :
        |u * δ (ψ.rimEdge i) - δ (ψ.rimEdge i) / (copiesOver G (ψ.rimEdge i)).card| ≤ D * η := by
      rw [div_eq_mul_inv, mul_comm u, ← mul_sub, abs_mul, abs_sub_comm]
      exact mul_le_mul (hδ _) (hcount _) (abs_nonneg _) ((abs_nonneg _).trans (hδ e))
    simpa using Finset.sum_le_sum (s := copiesOver G e) (g := fun _ => D * η)
      (fun ψ _ => term ψ)
  have hcard : (Finset.univ.erase (7 : Fin 8)).card = 7 := by decide
  simpa [hcard, mul_assoc] using Finset.sum_le_sum (s := Finset.univ.erase (7 : Fin 8))
    (g := fun _ => ((copiesOver G e).card : ℝ) * (D * η)) (fun i _ => localBound i)

/-- Relative concentration of a positive count implies the reciprocal estimate
used to replace the denominators in (6.11). -/
theorem reciprocal_count_error {c μ η : ℝ} (hμ : 0 < μ) (hη : η ≤ 1/2)
    (hc : |c - μ| ≤ η * μ) : |c⁻¹ - μ⁻¹| ≤ 2 * η / μ := by
  obtain ⟨hl, _⟩ := abs_le.mp hc
  have hhalf : μ / 2 ≤ c := by nlinarith [mul_nonneg (sub_nonneg.mpr hη) hμ.le]
  have hpos : 0 < c := by linarith
  have hη0 : 0 ≤ η := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hc) hμ
  rw [show c⁻¹ - μ⁻¹ = (μ - c) / (c * μ) by field_simp, abs_div,
    abs_of_pos (mul_pos hpos hμ), abs_sub_comm, div_le_div_iff₀ (mul_pos hpos hμ) hμ]
  calc
    |c - μ| * μ ≤ (η * μ) * μ := mul_le_mul_of_nonneg_right hc hμ.le
    _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ η * μ by positivity) (show 0 ≤ 2*c-μ by linarith)]

end Pinwheel
end
end FractionalTriangleDecomposition
