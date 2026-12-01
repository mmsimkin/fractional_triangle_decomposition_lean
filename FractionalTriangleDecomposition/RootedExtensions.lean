import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Rooted extensions and their first moment

Definition 2.1 and the exact expectation in Corollary 4.3. A candidate
extension specifies an injection from the non-root vertices to the unused
host vertices. Its required edges omit all edges internal to the roots.
-/

namespace FractionalTriangleDecomposition.Rooted

open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal unitInterval
noncomputable section

variable {U V : Type*} [Fintype U] [Fintype V]

/-- Choices of images for every vertex outside the root set. -/
abbrev Candidate {S : Finset U} (φ : S ↪ V) :=
  {u : U // u ∉ S} ↪ {v : V // v ∉ Set.range φ}

/-- The injection on all vertices specified by a candidate. -/
def embed {S : Finset U} (φ : S ↪ V) (c : Candidate φ) : U ↪ V where
  toFun u := if hu : u ∈ S then φ ⟨u, hu⟩ else (c ⟨u, hu⟩).1
  inj' x y h := by
    dsimp only at h
    split at h <;> split at h
    · exact congrArg Subtype.val (φ.injective h)
    · exact False.elim ((c _).2 ⟨_, h⟩)
    · exact False.elim ((c _).2 ⟨_, h.symm⟩)
    · exact congrArg Subtype.val (c.injective (Subtype.ext h))

omit [Fintype U] [Fintype V] in
@[simp] theorem embed_root {S : Finset U} (φ : S ↪ V) (c : Candidate φ) (u : S) :
    embed φ c u = φ u := by
  change (if hu : (u : U) ∈ S then φ ⟨u, hu⟩ else (c ⟨u, hu⟩).1) = _
  rw [dif_pos u.2]

omit [Fintype U] [Fintype V] in
/-- Every injection extending the root map comes from a candidate. -/
theorem exists_candidate {S : Finset U} (φ : S ↪ V) (ψ : U ↪ V)
    (h : ∀ u : S, ψ u = φ u) : ∃ c : Candidate φ, embed φ c = ψ := by
  let c : Candidate φ := {
    toFun := fun u => ⟨ψ u, by
      rintro ⟨v, hv⟩
      exact u.2 ((ψ.injective ((h v).trans hv)) ▸ v.2)⟩
    inj' := fun a b hab => Subtype.ext (ψ.injective (congrArg Subtype.val hab)) }
  refine ⟨c, DFunLike.ext _ _ fun u => ?_⟩
  by_cases hu : u ∈ S
  · exact (embed_root φ c ⟨u,hu⟩).trans (h ⟨u,hu⟩).symm
  · change (if h : u ∈ S then φ ⟨u,h⟩ else (c ⟨u,h⟩).1) = _
    rw [dif_neg hu]
    rfl

theorem card_candidate {S : Finset U} (φ : S ↪ V) :
    Fintype.card (Candidate φ) =
      (Fintype.card V - S.card).descFactorial (Fintype.card U - S.card) := by
  simp only [Candidate, Fintype.card_embedding_eq]
  change (Fintype.card ((Set.range φ)ᶜ : Set V)).descFactorial
    (Fintype.card ((S : Set U)ᶜ : Set U)) = _
  rw [Fintype.card_compl_set, Fintype.card_compl_set, Fintype.card_range]
  simp

def rootedEdges (H : SimpleGraph U) (S : Finset U) : Finset (Sym2 U) :=
  H.edgeFinset.filter (fun e => ¬e.toFinset ⊆ S)

def imageEdges (H : SimpleGraph U) {S : Finset U} (φ : S ↪ V) (c : Candidate φ) :
    Finset (Sym2 V) := (rootedEdges H S).map (embed φ c).sym2Map

/-- The labeled rooted extension count X(H,G,S,φ). -/
def count (H : SimpleGraph U) (G : SimpleGraph V) {S : Finset U} (φ : S ↪ V) : ℕ :=
  (univ.filter (fun c : Candidate φ => (imageEdges H φ c : Set (Sym2 V)) ⊆ G.edgeSet)).card

omit [Fintype V] in
theorem imageEdges_nondiag (H : SimpleGraph U) {S : Finset U} (φ : S ↪ V) (c : Candidate φ) :
    ∀ e ∈ imageEdges H φ c, ¬e.IsDiag := by
  rintro _ he
  obtain ⟨a, ha, rfl⟩ := mem_map.mp he
  exact fun h => H.not_isDiag_of_mem_edgeFinset (mem_filter.mp ha).1
    ((Sym2.isDiag_map (embed φ c).injective).mp h)

/-- Under the independent-edge law, the probability of requiring a finite
set of distinct, non-loop edges is exactly p to its cardinality. -/
theorem probability_all_edges (p : I) (F : Finset (Sym2 V))
    (hF : ∀ e ∈ F, ¬e.IsDiag) :
    SimpleGraph.binomialRandom V p {G | (F : Set (Sym2 V)) ⊆ G.edgeSet} =
      (unitInterval.toNNReal p : ℝ≥0∞) ^ F.card := by
  have hm : MeasurableSet {G : SimpleGraph V | (F : Set (Sym2 V)) ⊆ G.edgeSet} := by
    apply Measurable.setOf
    change Measurable fun G : SimpleGraph V => ∀ e ∈ F, e ∈ G.edgeSet
    fun_prop
  rw [SimpleGraph.binomialRandom_eq_map, Measure.map_apply SimpleGraph.measurable_fromEdgeSet hm,
    setBernoulli_apply']
  let P : Sym2 V → Set Prop := fun _ => {True}
  have heq : (fun q : Sym2 V → Prop => {e | q e}) ⁻¹'
      (SimpleGraph.fromEdgeSet ⁻¹' {G : SimpleGraph V | (F : Set (Sym2 V)) ⊆ G.edgeSet}) =
      (F : Set (Sym2 V)).pi P := by
    ext q
    change ((F : Set (Sym2 V)) ⊆ (SimpleGraph.fromEdgeSet {e | q e}).edgeSet) ↔ _
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    simp only [Set.mem_pi, P, Set.mem_singleton_iff, eq_iff_iff, iff_true]
    exact ⟨fun h e he => (h he).1, fun h e he => ⟨h e he, hF e he⟩⟩
  rw [heq, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.singleton _)]
  calc
    _ = ∏ _e ∈ F, (unitInterval.toNNReal p : ℝ≥0∞) := by
      apply prod_congr rfl
      intro e he
      simp [hF e he, Sym2.diagSet, Measure.smul_apply, Measure.add_apply]
    _ = _ := by simp

/-- The exact first moment from Corollary 4.3 before its asymptotic estimate. -/
theorem expectation_count (H : SimpleGraph U) {S : Finset U} (φ : S ↪ V) (p : I) :
    ∫⁻ G, (count H G φ : ℝ≥0∞) ∂SimpleGraph.binomialRandom V p =
      ((Fintype.card V - S.card).descFactorial (Fintype.card U - S.card) : ℝ≥0∞) *
        (unitInterval.toNNReal p : ℝ≥0∞) ^ (rootedEdges H S).card := by
  let event := fun c : Candidate φ => {G : SimpleGraph V | (imageEdges H φ c : Set _) ⊆ G.edgeSet}
  have hmeas (c : Candidate φ) : MeasurableSet (event c) := by
    apply Measurable.setOf
    change Measurable fun G : SimpleGraph V => ∀ e ∈ imageEdges H φ c, e ∈ G.edgeSet
    fun_prop
  have hcount (G : SimpleGraph V) : (count H G φ : ℝ≥0∞) =
      ∑ c : Candidate φ, (event c).indicator (fun _ => (1 : ℝ≥0∞)) G := by
    simp [count, event, Set.indicator, Finset.sum_boole]
  simp_rw [hcount]
  rw [lintegral_finsetSum _ (fun c _ => measurable_const.indicator (hmeas c))]
  simp_rw [lintegral_indicator (hmeas _), lintegral_const, Measure.restrict_apply_univ]
  simp only [one_mul, event]
  simp_rw [probability_all_edges p _ (imageEdges_nondiag H φ _)]
  simp only [imageEdges, card_map, sum_const, card_univ, nsmul_eq_mul, card_candidate]

end
end FractionalTriangleDecomposition.Rooted
