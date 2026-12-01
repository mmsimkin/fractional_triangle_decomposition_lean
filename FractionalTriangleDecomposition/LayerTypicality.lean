import FractionalTriangleDecomposition.RootedLaw
import FractionalTriangleDecomposition.PatternGraph

/-! # Applying Corollary 4.3 to the layered wheel patterns -/

namespace FractionalTriangleDecomposition

open Filter Finset
open scoped Classical unitInterval
noncomputable section

namespace Rooted

theorem density_of_quarter_bound {U : Type*} [Fintype U] (H : SimpleGraph U) (S : Finset U)
    (h : ∀ W, Disjoint W S → 4*(RootedDensity.graphExtra H S W).card ≤ 11*W.card) :
    Density H S (11/4) := by
  intro W hW
  have he : H.edgeFinset.filter (fun e => e.toFinset ⊆ S ∪ W ∧ ¬ e.toFinset ⊆ S) =
      RootedDensity.graphExtra H S W := by
    ext e
    simp [RootedDensity.graphExtra]
  rw [he]
  have hh : 4*((RootedDensity.graphExtra H S W).card:ℝ) ≤ 11*(W.card:ℝ) := by
    exact_mod_cast h W hW
  linarith

theorem rootedEdges_eq_graphExtra_univ {U : Type*} [Fintype U] (H : SimpleGraph U) (S : Finset U) :
    rootedEdges H S = RootedDensity.graphExtra H S Finset.univ := by
  ext e
  simp [rootedEdges, RootedDensity.graphExtra]
  exact fun _ _ => subset_trans (subset_univ _) subset_union_right

end Rooted

namespace LayerDensity
open RootedDensity Rooted

abbrev Pairs := {x : Fin 6 × Fin 7 // genericPair (x.1.val+1) (x.2.val+1) = true}
abbrev Triples := {x : Fin 7 × Fin 7 // genericTriple (x.1.val+1) (x.2.val+1) = true}

private theorem sizes_double : ∀ x : Pairs,
    (doubleRoots (x.val.1.val+1) (x.val.2.val+1)).card = 4 ∧
    (extraEdges (doubleEnds (x.val.1.val+1)) (doubleRoots (x.val.1.val+1) (x.val.2.val+1))
      Finset.univ).card = 31 := by decide +kernel

private theorem sizes_triple : ∀ x : Triples,
    (tripleRoots (x.val.1.val+1) (x.val.2.val+1)).card = 4 ∧
    (extraEdges (tripleEnds (x.val.1.val+1)) (tripleRoots (x.val.1.val+1) (x.val.2.val+1))
      Finset.univ).card = 46 := by decide +kernel

def pairGraph (x : Pairs) := graph (doubleEnds (x.val.1.val+1))
def pairRoots (x : Pairs) := doubleRoots (x.val.1.val+1) (x.val.2.val+1)
def tripleGraph (x : Triples) := graph (tripleEnds (x.val.1.val+1))
def lastRoots (x : Triples) := tripleRoots (x.val.1.val+1) (x.val.2.val+1)

theorem pair_scale (x : Pairs) (n p : ℝ) :
    scale (pairGraph x) (pairRoots x) n p = n^13*p^31 := by
  rw [scale, rootedEdges_eq_graphExtra_univ, pairGraph, pairRoots, card_graphExtra _ (simple_double _),
    (sizes_double x).1, (sizes_double x).2, Fintype.card_fin]

theorem triple_scale (x : Triples) (n p : ℝ) :
    scale (tripleGraph x) (lastRoots x) n p = n^20*p^46 := by
  rw [scale, rootedEdges_eq_graphExtra_univ, tripleGraph, lastRoots, card_graphExtra _ (simple_triple _),
    (sizes_triple x).1, (sizes_triple x).2, Fintype.card_fin]

variable (law : ExtensionLaw) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (p : ℕ → I) (hp : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-(4/11:ℝ)+ε) ≤ (p n:ℝ))

include law hε hε' hp

private theorem typical_of_density {U : Type} [Fintype U] (H : SimpleGraph U)
    (S : Finset U) (hH : Density H S (11/4)) :
    WithHighProbability p (fun n G => Typical H S G (p n) ε) := by
  apply law H S (11/4) ε (by norm_num) hH hε hε' p
  convert hp using 3; norm_num

/-- Claim 5.11, simultaneously for all 37 pairs and all root injections. -/
theorem double_counts_whp : WithHighProbability p (fun n G =>
    ∀ (x : Pairs) (φ : pairRoots x ↪ Fin n),
      |(count (pairGraph x) G φ : ℝ) - (n:ℝ)^13*(p n:ℝ)^31| ≤
        (n:ℝ)^(-ε/6)*((n:ℝ)^13*(p n:ℝ)^31)) := by
  apply WithHighProbability.forall_finite
  intro x
  have h := typical_of_density law hε hε' p hp (pairGraph x) (pairRoots x)
    (density_of_quarter_bound _ _ (double_graph_density _ _ x.property))
  apply h.mono
  filter_upwards with n
  intro G hG φ
  simpa only [Fintype.card_fin, pair_scale] using hG.counts φ

/-- Claim 5.15, simultaneously for all 12 triples and all root injections. -/
theorem triple_counts_whp : WithHighProbability p (fun n G =>
    ∀ (x : Triples) (φ : lastRoots x ↪ Fin n),
      |(count (tripleGraph x) G φ : ℝ) - (n:ℝ)^20*(p n:ℝ)^46| ≤
        (n:ℝ)^(-ε/6)*((n:ℝ)^20*(p n:ℝ)^46)) := by
  apply WithHighProbability.forall_finite
  intro x
  have h := typical_of_density law hε hε' p hp (tripleGraph x) (lastRoots x)
    (density_of_quarter_bound _ _ (triple_graph_density _ _ x.property))
  apply h.mono
  filter_upwards with n
  intro G hG φ
  simpa only [Fintype.card_fin, triple_scale] using hG.counts φ

/-- The second extension of Definition 5.16 for every colored graph in Claim 5.17. -/
theorem colored_completion_whp : WithHighProbability p (fun n G => ∀ i : Fin 6,
    Typical (graph (colored i).ends) (colored i).fixed G (p n) ε) := by
  apply WithHighProbability.forall_finite
  intro i
  exact typical_of_density law hε hε' p hp _ _ (density_of_quarter_bound _ _ (colored_graph_density i))

end LayerDensity

end
end FractionalTriangleDecomposition
