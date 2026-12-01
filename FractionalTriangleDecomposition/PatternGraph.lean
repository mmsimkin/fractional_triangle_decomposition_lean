import FractionalTriangleDecomposition.ColoredDensity

/-! # The glued wheels as simple graphs -/

namespace FractionalTriangleDecomposition.RootedDensity

open Finset
variable {V E : Type*}

def edgeLabel (ends : E → V × V) (k : E) : Sym2 V := s((ends k).1, (ends k).2)
def graph (ends : E → V × V) : SimpleGraph V := SimpleGraph.fromEdgeSet (Set.range (edgeLabel ends))

/-- The edge list of the simple graph has neither loops nor multiple edges. -/
def SimpleLabels (ends : E → V × V) : Prop :=
  (∀ k, (ends k).1 ≠ (ends k).2) ∧ Function.Injective (edgeLabel ends)

instance [DecidableEq V] [DecidableEq E] [Fintype E] (ends : E → V × V) :
    Decidable (SimpleLabels ends) := by unfold SimpleLabels Function.Injective; infer_instance

open scoped Classical in
noncomputable def graphExtra [Fintype V] (H : SimpleGraph V) (S W : Finset V) : Finset (Sym2 V) :=
  Finset.univ.filter fun e => e ∈ H.edgeSet ∧ e.toFinset ⊆ S ∪ W ∧ ¬e.toFinset ⊆ S

theorem card_graphExtra [DecidableEq V] [Fintype E] [Fintype V]
    (ends : E → V × V) (simple : SimpleLabels ends) (S W : Finset V) :
    (graphExtra (graph ends) S W).card = (extraEdges ends S W).card := by
  classical
  let emb : E ↪ Sym2 V := ⟨edgeLabel ends, simple.2⟩
  have he : graphExtra (graph ends) S W = (extraEdges ends S W).map emb := by
    ext e
    simp only [graphExtra, Finset.mem_filter, Finset.mem_univ, true_and, graph,
      SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_range, Finset.mem_map]
    constructor
    · rintro ⟨⟨⟨k,rfl⟩,_⟩,hs,hw⟩
      refine ⟨k, ?_, rfl⟩
      simpa [extraEdges, edgeLabel, Sym2.toFinset_mk_eq, Finset.insert_subset_iff, and_assoc] using And.intro hs hw
    · rintro ⟨k, hk, rfl⟩
      refine ⟨⟨⟨k,rfl⟩, ?_⟩, ?_⟩
      · exact simple.1 k
      · simpa [emb, extraEdges, edgeLabel, Sym2.toFinset_mk_eq, Finset.insert_subset_iff, and_assoc] using hk
  rw [he, Finset.card_map]

end FractionalTriangleDecomposition.RootedDensity

namespace FractionalTriangleDecomposition.LayerDensity

open RootedDensity

theorem simple_double : ∀ i : Fin 6, SimpleLabels (doubleEnds (i.val+1)) := by
  decide +kernel

theorem simple_triple : ∀ j : Fin 7, SimpleLabels (tripleEnds (j.val+1)) := by
  decide +kernel

theorem simple_colored : ∀ h : Fin 6, SimpleLabels (colored h).ends := by decide +kernel

theorem double_graph_density (i : Fin 6) (j : Fin 7) (h : genericPair (i.val+1) (j.val+1) = true)
    (W : Finset (Fin 17)) (hW : Disjoint W (doubleRoots (i.val+1) (j.val+1))) :
    4*(graphExtra (graph (doubleEnds (i.val+1))) (doubleRoots (i.val+1) (j.val+1)) W).card ≤
      11*W.card := by
  rw [card_graphExtra _ (simple_double i)]
  exact double_density i j h W hW

theorem triple_graph_density (j m : Fin 7) (h : genericTriple (j.val+1) (m.val+1) = true)
    (W : Finset (Fin 24)) (hW : Disjoint W (tripleRoots (j.val+1) (m.val+1))) :
    4*(graphExtra (graph (tripleEnds (j.val+1))) (tripleRoots (j.val+1) (m.val+1)) W).card ≤
      11*W.card := by
  rw [card_graphExtra _ (simple_triple j)]
  exact triple_density j m h W hW

theorem colored_graph_density (h : Fin 6) (W : Finset (Fin (colored h).order))
    (hW : Disjoint W (colored h).fixed) :
    4*(graphExtra (graph (colored h).ends) (colored h).fixed W).card ≤ 11*W.card := by
  rw [card_graphExtra _ (simple_colored h)]
  exact colored_density h W hW

end FractionalTriangleDecomposition.LayerDensity
