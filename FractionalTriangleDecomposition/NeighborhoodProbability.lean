import FractionalTriangleDecomposition.Chernoff
import FractionalTriangleDecomposition.RootedExtensions
import FractionalTriangleDecomposition.RandomGraph

/-! # Degree and codegree concentration (Claim 5.1)

For a fixed set of one or two roots, the edge sets joining distinct exterior
vertices to the roots are disjoint. This realizes the common-neighbor count
as a sum of independent Bernoulli variables with parameter p to the root count.
-/

namespace FractionalTriangleDecomposition.Neighborhood

open MeasureTheory ProbabilityTheory Finset
open scoped Classical unitInterval
noncomputable section

variable {V : Type*} [Fintype V]

def event (F : Finset (Sym2 V)) : Set (SimpleGraph V) := {G | (F : Set _) ⊆ G.edgeSet}

theorem independent_events {ι : Type*} (p : I) (F : ι → Finset (Sym2 V))
    (hF : ∀ i, ∀ e ∈ F i, ¬e.IsDiag) (hdis : Pairwise (fun i j => Disjoint (F i) (F j))) :
    iIndepSet (fun i => event (F i)) (SimpleGraph.binomialRandom V p) := by
  apply (iIndepSet_iff_meas_biInter (fun _ => Set.Finite.measurableSet (Set.toFinite _))).2
  intro s
  have he : (⋂ i ∈ s, event (F i)) = event (s.biUnion F) := by
    ext G
    simp [event, Set.subset_def]
    grind
  rw [he, event, Rooted.probability_all_edges]
  · rw [card_biUnion (fun _ _ _ _ hij => hdis hij), ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [event, Rooted.probability_all_edges p _ (hF i)]
  · intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact hF i e hi

def spoke (S : Finset V) (z : {x : V // x ∉ S}) : Finset (Sym2 V) :=
  S.image fun u => s(u,z.val)

omit [Fintype V] in
theorem spoke_nondiag (S : Finset V) (z : {x : V // x ∉ S}) (e : Sym2 V) (he : e ∈ spoke S z) :
    ¬e.IsDiag := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp he
  exact fun h => z.property ((Sym2.mk_isDiag_iff.mp h) ▸ hu)

omit [Fintype V] in
theorem spoke_card (S : Finset V) (z : {x : V // x ∉ S}) : (spoke S z).card = S.card := by
  apply card_image_of_injective
  intro u v h
  rcases Sym2.eq_iff.mp h with h | h
  · exact h.1
  · exact h.1.trans h.2

omit [Fintype V] in
theorem spoke_disjoint (S : Finset V) : Pairwise (fun a b => Disjoint (spoke S a) (spoke S b)) := by
  intro a b hab
  apply disjoint_left.mpr
  intro e ha hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,he⟩ := mem_image.mp hb
  rcases Sym2.eq_iff.mp he with ⟨_,h⟩ | ⟨h,_⟩
  · exact hab (Subtype.ext h.symm)
  · exact a.property (h ▸ hy)

def neighbors (G : SimpleGraph V) (S : Finset V) : Finset V :=
  univ.filter fun z => z ∉ S ∧ ∀ u ∈ S, G.Adj u z

omit [Fintype V] in
theorem mem_event_spoke (G : SimpleGraph V) (S : Finset V) (z : {x : V // x ∉ S}) :
    G ∈ event (spoke S z) ↔ ∀ u ∈ S, G.Adj u z.val := by
  simp [event, spoke, Set.subset_def]

private def bernoulli (S : Finset V) (z : {x : V // x ∉ S}) : SimpleGraph V → ℝ :=
  (event (spoke S z)).indicator (fun _ => 1)

private theorem sum_bernoulli (S : Finset V) (G : SimpleGraph V) :
    (∑ z, bernoulli S z G) = ((neighbors G S).card : ℝ) := by
  simp only [bernoulli, Set.indicator, mem_event_spoke, Finset.sum_boole]
  congr 1
  apply Finset.card_bij (fun z _ => z.val)
  · intro z hz
    exact Finset.mem_filter.mpr ⟨mem_univ _, z.property, (Finset.mem_filter.mp hz).2⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro z hz
    obtain ⟨hz',h⟩ := (Finset.mem_filter.mp hz).2
    exact ⟨⟨z,hz'⟩, by simpa using h, rfl⟩

/-- The exact finite-sample two-sided Chernoff bound. -/
theorem neighbors_chernoff (p : I) (S : Finset V) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    let m : ℝ := (Fintype.card V - S.card : ℕ)*(p:ℝ)^S.card
    (SimpleGraph.binomialRandom V p).real {G | δ*m ≤ |((neighbors G S).card : ℝ) - m|} ≤
      2*Real.exp (-(m*δ^2)/3) := by
  let μ := SimpleGraph.binomialRandom V p
  have hX : ∀ z G, bernoulli S z G = 0 ∨ bernoulli S z G = 1 := by
    intro z G
    by_cases h : G ∈ event (spoke S z) <;> simp [bernoulli, h]
  have hind : iIndepFun (bernoulli S) μ := (independent_events p (spoke S) (spoke_nondiag S) (spoke_disjoint S)).iIndepFun_indicator
    (β := ℝ)
  have hmean (z : {x : V // x ∉ S}) : ∫ G, bernoulli S z G ∂μ = (p:ℝ)^S.card := by
    rw [bernoulli, integral_indicator (Set.toFinite _).measurableSet, setIntegral_const]
    simp only [smul_eq_mul, mul_one, measureReal_def, μ, event,
      Rooted.probability_all_edges p _ (spoke_nondiag S z), ENNReal.toReal_pow, spoke_card]
    rfl
  have h := multiplicative_chernoff μ (bernoulli S) hX hind hδ hδ'
  have hcard : Fintype.card {x : V // x ∉ S} = Fintype.card V - S.card := by
    simp
  simpa only [hmean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Finset.sum_apply,
    sum_bernoulli, μ] using h

end
end FractionalTriangleDecomposition.Neighborhood
