import FractionalTriangleDecomposition.Basic

/-! # The bowtie and vertex correction (Definition 5.2 and Section 6.2)

The labels 0, 1, 2, 3, 4, 5, 6 stand for u, v, a₁, a₂, b₁, b₂, c.
We count labelled embeddings, as in the rooted counts in Claim 5.3.
-/

namespace FractionalTriangleDecomposition

open scoped BigOperators Classical
noncomputable section

def bowtieFace : Fin 4 → Finset (Fin 7)
  | 0 => {0, 2, 3}
  | 1 => {6, 4, 5}
  | 2 => {6, 2, 3}
  | 3 => {1, 4, 5}

variable {V : Type*} (G : SimpleGraph V)

/-- Requiring all four faces to be triangles prescribes precisely the ten bowtie edges. -/
abbrev Bowtie := {f : Fin 7 ↪ V // ∀ i : Fin 4, G.IsNClique 3 ((bowtieFace i).map f)}

def Bowtie.face (b : Bowtie G) (i : Fin 4) : Triangle G :=
  ⟨(bowtieFace i).map b.val, b.property i⟩

def triangleIndicator (t : Triangle G) : Triangle G → ℝ := Pi.single t 1

/-- The signed weighting in Definition 5.2. -/
def bowtieWeight (b : Bowtie G) : Triangle G → ℝ :=
  triangleIndicator G (b.face G 0) + triangleIndicator G (b.face G 1) -
  triangleIndicator G (b.face G 2) - triangleIndicator G (b.face G 3)

variable [Fintype V]

@[simp] theorem vertexWeight_indicator (x : V) (t : Triangle G) :
    vertexWeight G x (triangleIndicator G t) = if x ∈ t.val then 1 else 0 := by
  change (∑ s : Triangle G, if x ∈ s.val then Pi.single t (1 : ℝ) s else 0) = _
  rw [Finset.sum_eq_single t]
  · simp
  · intro s _ h
    simp [Pi.single_eq_of_ne h]
  · simp

/-- All internal vertex contributions cancel. -/
theorem vertexWeight_bowtie (b : Bowtie G) (x : V) :
    vertexWeight G x (bowtieWeight G b) =
      (if b.val 0 = x then 1 else 0) - (if b.val 1 = x then 1 else 0) := by
  simp only [bowtieWeight, map_sub, map_add, vertexWeight_indicator, Bowtie.face]
  by_cases h : ∃ i, b.val i = x
  · obtain ⟨i, rfl⟩ := h
    simp only [Function.Embedding.apply_eq_iff_eq]
    fin_cases i <;> norm_num [bowtieFace, Fin.ext_iff]
  · have hn (i : Fin 4) : x ∉ (bowtieFace i).map b.val := by
      rintro hx
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hx
      exact h ⟨j, hj⟩
    have hroot (i : Fin 7) : b.val i ≠ x := fun e => h ⟨i, e⟩
    simp [hn, hroot]

def bowtiesAt (u v : V) : Finset (Bowtie G) :=
  Finset.univ.filter fun b => b.val 0 = u ∧ b.val 1 = v

/-- The inner average in the formula for φ₀. The diagonal is empty. -/
def meanBowtie (u v : V) : Triangle G → ℝ :=
  ((bowtiesAt G u v).card : ℝ)⁻¹ • ∑ b ∈ bowtiesAt G u v, bowtieWeight G b

theorem vertexWeight_meanBowtie (u v x : V)
    (hex : u ≠ v → (bowtiesAt G u v).Nonempty) :
    vertexWeight G x (meanBowtie G u v) =
      (if u = x then 1 else 0) - (if v = x then 1 else 0) := by
  rw [meanBowtie, map_smul, map_sum]
  let d : ℝ := (if u = x then 1 else 0) - (if v = x then 1 else 0)
  have he : ∀ b ∈ bowtiesAt G u v, vertexWeight G x (bowtieWeight G b) = d := by
    intro b hb
    obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp hb).2
    rw [vertexWeight_bowtie, h₁, h₂]
  rw [Finset.sum_congr rfl he]
  by_cases huv : u = v
  · subst v
    simp [d]
  · have hc : ((bowtiesAt G u v).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr (hex huv))
    change _ = d
    simp only [Finset.sum_const, nsmul_eq_mul, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

def correctedWeight (w : Triangle G → ℝ) : Triangle G → ℝ :=
  w - (Fintype.card V : ℝ)⁻¹ • ∑ u, vertexDefect G w u • ∑ v, meanBowtie G u v

/-- The algebraic part of Lemma 6.2, using (6.2) in the last step. -/
theorem vertexBalanced_correctedWeight (w : Triangle G → ℝ)
    (hsum : ∑ u, vertexDefect G w u = 0)
    (hex : ∀ u v : V, u ≠ v → (bowtiesAt G u v).Nonempty) :
    VertexBalanced G (correctedWeight G w) := by
  intro x
  have : Nonempty V := ⟨x⟩
  simp only [correctedWeight, map_sub, map_smul, map_sum, smul_eq_mul,
    vertexWeight_meanBowtie G _ _ _ (hex _ _), Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_one, hsum, sub_zero,
    mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [vertexDefect, field]

theorem vertexBalanced_correctedUniform (hT : Nonempty (Triangle G))
    (hex : ∀ u v : V, u ≠ v → (bowtiesAt G u v).Nonempty) :
    VertexBalanced G (correctedWeight G (uniformWeight G)) :=
  vertexBalanced_correctedWeight G _ (sum_vertexDefect_uniform G hT) hex

end
end FractionalTriangleDecomposition
