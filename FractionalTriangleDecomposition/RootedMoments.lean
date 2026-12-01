import FractionalTriangleDecomposition.MomentTail
import FractionalTriangleDecomposition.ConcentrationUnion

/-! # An unconditional rooted extension law

To discharge the external concentration input to Section 4, apply a
fixed even moment to the same Bernoulli polynomial, with the same bounds
on its derivatives. The moment order can depend on the pattern and ε.
-/

namespace FractionalTriangleDecomposition.Rooted

open MeasureTheory Filter Finset Real PolynomialMoments
open scoped Classical Topology unitInterval
noncomputable section

variable {U V : Type} [Fintype U] [Fintype V] {S : Finset U}

omit [Fintype V] in
private theorem centered_family (H : SimpleGraph U) (φ : S ↪ V)
    (C : Finset (Candidate φ)) (p : ℝ) (G : SimpleGraph V) :
    ∑ i : C, centered SimpleGraph.edgeSet p (imageEdges H φ i) G =
      (familyCount H φ C G : ℝ) - familyMean H C p := by
  simp only [centered, sum_sub_distrib]
  congr 1
  · unfold indicator familyCount
    rw [sum_coe_sort C (fun c => if (imageEdges H φ c : Set _) ⊆ G.edgeSet then (1:ℝ) else 0)]
    simp
  · simp [familyMean, imageEdges]

omit [Fintype V] in
private theorem family_means (H : SimpleGraph U) (φ : S ↪ V)
    (C : Finset (Candidate φ)) (p : ℝ) :
    ∑ i : C, p^(imageEdges H φ i).card = familyMean H C p := by simp [familyMean, imageEdges]

/-- The derivative of a subfamily is at most that of the whole count. -/
private theorem family_derivative (H : SimpleGraph U) (φ : S ↪ V) (C : Finset (Candidate φ))
    {p : ℝ} (hp : 0 ≤ p) (A : Finset (Sym2 V)) :
    (∑ i : C, if A ⊆ imageEdges H φ i then p^((imageEdges H φ i \ A).card) else 0) ≤
      derivativeMean H φ p A := by
  rw [sum_coe_sort C (fun c => if A ⊆ imageEdges H φ c then p^((imageEdges H φ c \ A).card) else 0)]
  apply sum_le_univ_sum_of_nonneg
  intro c
  split <;> positivity

private theorem family_tail_mul (H : SimpleGraph U) (S : Finset U) {α ε : ℝ}
    (hα : 0 < α) (hd : Density H S α) (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    (φ : S ↪ Fin n) (C : Finset (Candidate φ)) (p : I) (hp : (n:ℝ)^(-1/α+ε) ≤ (p:ℝ))
    (l : ℕ) :
    let B := ((Fintype.card U + 1 : ℕ) : ℝ)^Fintype.card U
    let k := (rootedEdges H S).card
    let M := scale H S n p
    (SimpleGraph.binomialRandom (Fin n) p).real {G |
      (n:ℝ)^(-ε/5)*M < |(familyCount H φ C G:ℝ)-familyMean H C p|} ≤
      (2*2^(2*l))*(1+2^((2*l)*k)*B)^(2*l)*(n:ℝ)^(-(3*ε/5*l)) := by
  let B := ((Fintype.card U + 1 : ℕ) : ℝ)^Fintype.card U
  let k := (rootedEdges H S).card
  let M := scale H S n p
  let D := B*(n:ℝ)^(-ε)*M
  let R := (n:ℝ)^ε
  let t := (n:ℝ)^(-ε/5)*M
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hpp : 0 < (p:ℝ) := (rpow_pos_of_pos hn₀ _).trans_le hp
  have hM : 0 < M := by dsimp [M,scale]; positivity
  have hR : 1 ≤ R := one_le_rpow hn' hε.le
  have hD : 0 ≤ D := by dsimp [D,B]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let allowed : Finset (Sym2 (Fin n)) := univ.filter (fun e => ¬e.IsDiag)
  let E := fun i : C => imageEdges H φ i.val
  have hE : ∀ i, E i ⊆ allowed := fun i e he =>
    mem_filter.mpr ⟨mem_univ _, imageEdges_nondiag H φ _ e he⟩
  have hEdgeMean (A : Finset (Sym2 (Fin n))) (hA : A ⊆ allowed) :
      ∫ G, indicator SimpleGraph.edgeSet A G ∂μ = (p:ℝ)^A.card := by
    let ev := {G : SimpleGraph (Fin n) | (A : Set _) ⊆ G.edgeSet}
    have he : indicator SimpleGraph.edgeSet A = ev.indicator (fun _ => (1:ℝ)) := rfl
    rw [he, integral_indicator (Set.toFinite _).measurableSet, setIntegral_one_eq_measureReal,
      measureReal_def, probability_all_edges p A (fun e he => (mem_filter.mp (hA he)).2)]
    simp
  have h₀ : ∑ i : C, (p:ℝ)^(E i).card ≤ M :=
    (family_means H φ C p).trans_le (familyMean_le_scale H C p.2.1)
  have hderiv (A : Finset (Sym2 (Fin n))) (hA : A.Nonempty) :
      (∑ i : C, if A ⊆ E i then (p:ℝ)^((E i \ A).card) else 0) ≤ D := by
    have h := derivative_relative hα hε.le hd hn φ hp A hA
    apply le_trans _ h
    convert! family_derivative H φ C p.2.1 A using 1
    apply sum_congr rfl
    intro i _
    dsimp [E]
    congr! 6
  have htail := tail_mul_le μ SimpleGraph.edgeSet (p:ℝ) E allowed hEdgeMean hE p.2.1 p.2.2
    hR hM.le hD ht h₀ (by
      intro A hA
      apply le_trans _ (hderiv A hA)
      exact le_of_eq (sum_congr rfl (fun i _ => by congr! 6))) k (fun i => by simp [E,imageEdges,k]) l
  simp_rw [show ∀ G, (∑ i : C, centered SimpleGraph.edgeSet (p:ℝ) (E i) G) =
    (familyCount H φ C G:ℝ)-familyMean H C p from centered_family H φ C p] at htail
  have hRD : R*D = B*M := by
    dsimp [D,R]
    rw [rpow_neg hn₀.le]
    field_simp
  rw [hRD, show M+2^((2*l)*k)*(B*M) = (1+2^((2*l)*k)*B)*M by ring, mul_pow (1+2^((2*l)*k)*B) M] at htail
  have htR : t^(2*l)*R^l = M^(2*l)*(n:ℝ)^(3*ε/5*l) := by
    dsimp [t,R]
    rw [mul_pow, mul_right_comm]
    rw [show ((n:ℝ)^(-ε/5))^(2*l) = (n:ℝ)^((-ε/5)*(2*l:ℕ)) by
      rw [rpow_mul hn₀.le, rpow_natCast],
      show ((n:ℝ)^ε)^l = (n:ℝ)^(ε*l) by rw [rpow_mul hn₀.le, rpow_natCast],
      ← rpow_add hn₀]
    push_cast
    ring_nf
  rw [htR] at htail
  dsimp only
  rw [rpow_neg hn₀.le, ← div_eq_mul_inv, le_div_iff₀ (rpow_pos_of_pos hn₀ _)]
  apply le_of_mul_le_mul_left (a := M^(2*l)) _ (pow_pos hM _)
  change M^(2*l)*(_ * _) ≤ _
  convert htail using 1 <;> ring

/-- The uniform extension-count bounds, proved by a fixed high moment of
the extension polynomial followed by a union bound. -/
theorem family_concentration_moments (H : SimpleGraph U) (S : Finset U) (α ε : ℝ)
    (hα : 0 < α) (hd : Density H S α) (hε : 0 < ε) (p : ℕ → I)
    (hp : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-1/α+ε) ≤ (p n:ℝ)) :
    FamilyConcentration H S ε p := by
  obtain ⟨l,hl⟩ := exists_nat_gt ((S.card+1 : ℝ)/(3*ε/5))
  have hgain : (S.card+1 : ℝ) < 3*ε/5*l := by
    have h := (div_lt_iff₀ (by positivity : 0 < 3*ε/5)).mp hl
    linarith
  let k := (rootedEdges H S).card
  let B := ((Fintype.card U + 1 : ℕ) : ℝ)^Fintype.card U
  let K : ℝ := (2*2^(2*l))*(1+2^((2*l)*k)*B)^(2*l)
  let q := fun n : ℕ => K*(n:ℝ)^(-(3*ε/5*l))
  apply family_concentration_of_tail H S ε p q
  · intro n; dsimp [q,K,B]; positivity
  · have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr hgain)).comp tendsto_natCast_atTop_atTop).const_mul K
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
    simp only [Function.comp_apply, q]
    rw [show -(3*ε/5*l - (S.card+1:ℝ)) = ((S.card+1:ℕ):ℝ) + -(3*ε/5*l) by push_cast; ring,
      rpow_add hn₀, rpow_natCast]
    ring
  · filter_upwards [hp, eventually_ge_atTop (1:ℕ)] with n hpn hn
    intro φ v
    exact family_tail_mul H S hα hd hε hn φ (family φ v) (p n) hpn l

/-- Corollary 4.3 for arbitrary rooted graphs, unconditionally. -/
theorem extensionLaw : ExtensionLaw := by
  intro U inst H S α ε hα hd hε hε' p hp
  exact typical_of_family_concentration H S hε hε' p
    (family_concentration_moments H S α ε hα hd hε p hp)

end
end FractionalTriangleDecomposition.Rooted
