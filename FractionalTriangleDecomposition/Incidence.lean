import FractionalTriangleDecomposition.Basic

/-! # Counting and summing triangles through a pair of vertices -/

namespace FractionalTriangleDecomposition

open scoped BigOperators Classical
noncomputable section

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def pairTriangles (u v : V) : Finset (Triangle G) :=
  Finset.univ.filter fun t => u ≠ v ∧ u ∈ t.val ∧ v ∈ t.val

@[simp] theorem mem_pairTriangles (t : Triangle G) (u v : V) :
    t ∈ pairTriangles G u v ↔ u ≠ v ∧ u ∈ t.val ∧ v ∈ t.val := by simp [pairTriangles]

theorem pairTriangles_of_adj {u v : V} (h : G.Adj u v) :
    pairTriangles G u v = incidentTriangles G ⟨s(u,v), h⟩ := by
  ext t
  simp [Sym2.toFinset_mk_eq, h.ne, Finset.insert_subset_iff]

theorem pairTriangles_of_not_adj {u v : V} (h : ¬ G.Adj u v) : pairTriangles G u v = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hne, hu, hv⟩ := (mem_pairTriangles G t u v).mp ht
  exact h (t.property.isClique hu hv hne)

/-- The third vertex bijects triangles on an edge with common neighbors of its endpoints. -/
theorem card_pairTriangles {u v : V} (h : G.Adj u v) :
    (pairTriangles G u v).card = Fintype.card (G.commonNeighbors u v) := by
  symm
  change Finset.univ.card = _
  let face (z : G.commonNeighbors u v) : Triangle G :=
    ⟨{u,v,z.val}, SimpleGraph.is3Clique_triple_iff.mpr ⟨h, z.property.1, z.property.2⟩⟩
  apply Finset.card_bij (fun z _ => face z)
  · intro z _
    simp [face, h.ne]
  · intro a _ b _ hab
    have hb : a.val ∈ (face b).val := by rw [← hab]; simp [face]
    have ha₁ := a.property.1.ne.symm
    have ha₂ := a.property.2.ne.symm
    exact Subtype.ext (by simpa [face, ha₁, ha₂] using hb)
  · intro t ht
    obtain ⟨_, hu, hv⟩ := (mem_pairTriangles G t u v).mp ht
    have hs : {u,v} ⊆ t.val := by simp [Finset.insert_subset_iff, hu, hv]
    have hc : (t.val \ {u,v}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hs, t.property.card_eq]
      simp [h.ne]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
    have hm : z ∈ t.val \ {u,v} := by simp [hz]
    obtain ⟨hzt, hzuv⟩ := Finset.mem_sdiff.mp hm
    have hzu : z ≠ u := by rintro rfl; simp at hzuv
    have hzv : z ≠ v := by rintro rfl; simp at hzuv
    refine ⟨⟨z, t.property.isClique hu hzt hzu.symm, t.property.isClique hv hzt hzv.symm⟩,
      Finset.mem_univ _, Subtype.ext ?_⟩
    change {u, v, z} = t.val
    have he := Finset.sdiff_union_of_subset hs
    rw [hz] at he
    rw [← he]
    ext y
    simp [or_comm]

def pairWeight (w : Triangle G → ℝ) (u v : V) : ℝ :=
  ∑ t ∈ pairTriangles G u v, w t

/-- At a fixed vertex, every triangle is counted twice by incident edges. -/
theorem sum_pairWeight (w : Triangle G → ℝ) (u : V) :
    ∑ v, pairWeight G w u v = 2 * vertexWeight G u w := by
  simp only [pairWeight, pairTriangles, Finset.sum_filter]
  change _ = 2 * ∑ t : Triangle G, if u ∈ t.val then w t else 0
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases hu : u ∈ t.val
  · simp only [hu, true_and, if_true]
    rw [← Finset.sum_filter]
    have he : Finset.univ.filter (fun v => u ≠ v ∧ v ∈ t.val) = t.val.erase u := by
      ext v
      simp [ne_comm]
    simp [he, Finset.card_erase_of_mem hu, t.property.card_eq]
  · simp [hu]

theorem sum_pairWeight_neighbors (w : Triangle G → ℝ) (u : V) :
    ∑ v ∈ G.neighborFinset u, pairWeight G w u v = 2 * vertexWeight G u w := by
  rw [Finset.sum_subset (Finset.subset_univ (G.neighborFinset u))
    (f := fun v => pairWeight G w u v)]
  · exact sum_pairWeight G w u
  · intro v _ hv
    simp [pairWeight, pairTriangles_of_not_adj G (by simpa using hv : ¬G.Adj u v)]

/-- Vertex balance is exactly the cancellation used at the colored gadgets in Section 6.4. -/
theorem sum_discrepancy_neighbors (w : Triangle G → ℝ) (hw : VertexBalanced G w) (u : V) :
    ∑ v ∈ G.neighborFinset u, (pairWeight G w u v - 1) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_subset (Finset.subset_univ (G.neighborFinset u))
    (f := fun v => pairWeight G w u v)]
  · simp [sum_pairWeight G w u, hw u]
    ring
  · intro v _ hv
    simp [pairWeight, pairTriangles_of_not_adj G (by simpa using hv : ¬G.Adj u v)]

end
end FractionalTriangleDecomposition
