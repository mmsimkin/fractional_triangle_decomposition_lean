import FractionalTriangleDecomposition.GluedCounts

/-! # Equations (6.18) and its three-layer counterpart

Prescribing the receiving dart and the ordered source dart fixes four
vertices. For a generic pair or triple the induced graph on these labels
consists of exactly the two prescribed edges.
-/

namespace FractionalTriangleDecomposition.Pinwheel
open Finset WheelLabels RootedDensity
open scoped Classical
noncomputable section
universe u
variable {P V : Type u} [Fintype V] {G : SimpleGraph V}
variable {U K : Type*} [Fintype U] [Fintype K] [DecidableEq U]

def four (u v t h : U) : Fin 4 → U := ![u,v,t,h]

def destination (a b : G.Dart) (hd : Disjoint ({a.fst,a.snd} : Finset V) {b.fst,b.snd}) : Fin 4 ↪ V where
  toFun := four a.fst a.snd b.fst b.snd
  inj' := by
    have h₁ := a.fst_ne_snd
    have h₂ := b.fst_ne_snd
    simp only [Finset.disjoint_insert_left, Finset.mem_insert, Finset.mem_singleton,
      not_or, Finset.disjoint_singleton_left] at hd
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [four,ne_comm]

omit [Fintype U] [DecidableEq U] in
private theorem mem_labels {S : Finset U} (x : S) (l : Fin 4 ↪ U) (hS : S = Finset.univ.map l) :
    x.val ∈ Finset.univ.map l := by rw [← hS]; exact x.property

private def fromLabels (S : Finset U) (l : Fin 4 ↪ U) (d : Fin 4 ↪ V)
    (hS : S = Finset.univ.map l) : S ↪ V where
  toFun x := d ((Finset.mem_map.mp (mem_labels x l hS)).choose)
  inj' x y h := by
    have hx := (Finset.mem_map.mp (mem_labels x l hS)).choose_spec.2
    have hy := (Finset.mem_map.mp (mem_labels y l hS)).choose_spec.2
    exact Subtype.ext (hx.symm.trans ((congrArg l (d.injective h)).trans hy))

omit [Fintype V] [Fintype U] [DecidableEq U] in
private theorem fromLabels_at (S : Finset U) (l : Fin 4 ↪ U) (d : Fin 4 ↪ V)
    (hS : S = Finset.univ.map l) (j : Fin 4) (hj : l j ∈ S) :
    fromLabels S l d hS ⟨l j,hj⟩ = d j := by
  let x : S := ⟨l j,hj⟩
  exact congrArg d (l.injective ((Finset.mem_map.mp (mem_labels x l hS)).choose_spec.2))

omit [Fintype V] [Fintype U] in
theorem mapsEdges_labels_iff (ends : K → U × U) (hn : ∀ k, (ends k).1 ≠ (ends k).2) (f : U ↪ V) :
    MapsEdges (G := G) (univ.image (edgeLabel ends)) f ↔ Rooted.Preserves (graph ends) G f := by
  constructor
  · intro h x y hxy
    have he : s(x,y) ∈ (graph ends).edgeSet := hxy
    rw [graph, SimpleGraph.edgeSet_fromEdgeSet] at he
    obtain ⟨⟨k,hk⟩,_⟩ := he
    apply h s(x,y)
    exact Finset.mem_image.mpr ⟨k,mem_univ _,hk⟩
  · intro h e he
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
    apply h (ends k).1 (ends k).2
    change edgeLabel ends k ∈ (graph ends).edgeSet
    rw [graph,SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨⟨k,rfl⟩,hn k⟩

/-- A pair of disjoint host darts prescribes a root map. The finite checks
of `rootEdges` identify exactly the two possible edges internal to the root. -/
theorem fixedSource_count {s : WheelFamily G P} {a : G.Dart}
    {edges : Finset (Sym2 U)} {u v t h : U}
    (M : PathModel s U (Anchored a edges u v) t h)
    (ends : K → U × U) (hset : edges = univ.image (edgeLabel ends))
    (hn : ∀ k, (ends k).1 ≠ (ends k).2) (l : Fin 4 ↪ U) (hl : l = four u v t h)
    (S : Finset U) (hS : S = univ.map l)
    (rootEdges : ∀ i j, s(l i,l j) ∈ edges →
      s(i,j) = s((0:Fin 4),1) ∨ s(i,j) = s((2:Fin 4),3))
    (b : G.Dart) (hd : Disjoint ({a.fst,a.snd} : Finset V) {b.fst,b.snd}) :
    ∃ φ : S ↪ V, s.sourceCount false b.toProd = Rooted.count (graph ends) G φ := by
  let d := destination a b hd
  let φ := fromLabels S l d hS
  have hm (i : Fin 4) : l i ∈ S := by rw [hS]; exact mem_map_of_mem l (mem_univ i)
  have hz (i : Fin 4) : φ ⟨l i,hm i⟩ = d i := fromLabels_at _ _ _ _ _ _
  have hsurj (x : S) : ∃ i, l i = x.val := by
    obtain ⟨i,_,hi⟩ := mem_map.mp (mem_labels x l hS)
    exact ⟨i,hi⟩
  have valid : Rooted.RootValid (graph ends) G φ := by
    intro x y hadj
    obtain ⟨i,hi⟩ := hsurj x
    obtain ⟨j,hj⟩ := hsurj y
    have he : s(l i,l j) ∈ (graph ends).edgeSet := hi ▸ hj ▸ hadj
    rw [graph, SimpleGraph.edgeSet_fromEdgeSet] at he
    obtain ⟨⟨k,hk⟩,_⟩ := he
    have hpair := rootEdges i j (hset ▸ hk ▸ mem_image_of_mem _ (mem_univ k))
    have hx : x = ⟨l i,hm i⟩ := Subtype.ext hi.symm
    have hy : y = ⟨l j,hm j⟩ := Subtype.ext hj.symm
    rw [hx,hy,hz,hz]
    change d.sym2Map s(i,j) ∈ G.edgeSet
    rcases hpair with hp | hp
    · rw [hp]; exact a.adj
    · rw [hp]; exact b.adj
  refine ⟨φ, ?_⟩
  rw [M.sourceCount_eq, Rooted.count_eq_full _ _ _ valid]
  congr 1
  ext f
  simp only [Finset.mem_filter, mem_univ, true_and,Anchored,hset,mapsEdges_labels_iff ends hn]
  have rest : (∀ x : S, f x.val = φ x) ↔ ∀ i : Fin 4, f (l i) = d i := by
    constructor
    · exact fun hf i => (hf ⟨l i,hm i⟩).trans (hz i)
    · intro hf x
      obtain ⟨i,hi⟩ := hsurj x
      have hx : x = ⟨l i,hm i⟩ := Subtype.ext hi.symm
      rw [hx,hz]
      exact hf i
  rw [rest]
  have hequiv : (∀ i : Fin 4, f (l i) = d i) ↔
      f u = a.fst ∧ f v = a.snd ∧ f t = b.fst ∧ f h = b.snd := by
    rw [hl]
    constructor
    · intro hp; exact ⟨hp 0,hp 1,hp 2,hp 3⟩
    · rintro ⟨hf0,hf1,hf2,hf3⟩ i
      fin_cases i
      · exact hf0
      · exact hf1
      · exact hf2
      · exact hf3
  rw [hequiv]
  tauto

omit [DecidableEq U] in
/-- When all four pattern labels are distinct, an injective path cannot put
a source endpoint at either receiving vertex. -/
theorem sourceCount_zero_touching {s : WheelFamily G P} {a : G.Dart}
    {edges : Finset (Sym2 U)} {u v t h : U}
    (M : PathModel s U (Anchored a edges u v) t h) (hl : Function.Injective (four u v t h))
    (x y : V) (hb : x ∈ ({a.fst,a.snd}:Finset V) ∨ y ∈ ({a.fst,a.snd}:Finset V)) :
    s.sourceCount false (x,y) = 0 := by
  rw [M.sourceCount_eq]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro f hf
  obtain ⟨⟨hu,hv,_⟩, ht,hh⟩ := (Finset.mem_filter.mp hf).2
  have neq (i j : Fin 4) (hij : i ≠ j) : f (four u v t h i) ≠ f (four u v t h j) :=
    f.injective.ne (hl.ne hij)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hb
  rcases hb with (e|e)|(e|e)
  · exact neq 2 0 (by decide) (ht.trans (e.trans hu.symm))
  · exact neq 2 1 (by decide) (ht.trans (e.trans hv.symm))
  · exact neq 3 0 (by decide) (hh.trans (e.trans hu.symm))
  · exact neq 3 1 (by decide) (hh.trans (e.trans hv.symm))

end
end FractionalTriangleDecomposition.Pinwheel
