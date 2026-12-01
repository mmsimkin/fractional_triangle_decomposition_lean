import FractionalTriangleDecomposition.GluedLabels

/-! # Source fibers and rooted graph counts

For a disjoint final source edge, prescribing its ordered image and that of
the receiving edge gives the four fixed labels in (6.18) and its three-wheel
analogue.
-/

namespace FractionalTriangleDecomposition.Pinwheel
open Finset WheelLabels
open scoped Classical
noncomputable section
universe u
variable {V P : Type u} [Fintype V] {G : SimpleGraph V}
variable {U W : Type*} [Fintype U] [Fintype W]

def MapsEdges (E : Finset (Sym2 U)) (f : U ↪ V) : Prop :=
  ∀ e ∈ E, f.sym2Map e ∈ G.edgeSet

def Anchored (a : G.Dart) (E : Finset (Sym2 U)) (u v : U) (f : U ↪ V) : Prop :=
  f u = a.fst ∧ f v = a.snd ∧ MapsEdges (G := G) E f

omit [Fintype V] in
theorem mapsEdges_wheel (f : Fin 9 ↪ V) : MapsEdges (G := G) wheelEdges f ↔
    ∀ i, G.IsNClique 3 ((Wheel.face i).map f) := by
  have he : MapsEdges (G := G) wheelEdges f ↔
      (∀ i : Fin 8, G.Adj (f 8) (f i.castSucc)) ∧
        ∀ i : Fin 8, G.Adj (f i.castSucc) (f (i+1).castSucc) := by
    simp [MapsEdges,wheelEdges,or_imp,forall_and]
  rw [he]
  simp only [Wheel.face,Finset.map_insert,Finset.map_singleton,SimpleGraph.is3Clique_triple_iff]
  exact ⟨fun ⟨s,r⟩ i => ⟨s i,s (i+1),r i⟩, fun h => ⟨fun i => (h i).1,fun i => (h i).2.2⟩⟩

omit [Fintype U] [Fintype W] [Fintype V] in
theorem mapsEdges_union [DecidableEq W] (g : WheelGluing U W) (E : Finset (Sym2 U)) (f : W ↪ V) :
    MapsEdges (G := G) (edgeUnion g E) f ↔
      MapsEdges (G := G) E (g.old.trans f) ∧ MapsEdges (G := G) wheelEdges (g.wheel.trans f) := by
  constructor
  · intro h
    constructor <;> intro e he <;> obtain ⟨x,y,rfl⟩ := Sym2.mk_surjective e
    · exact h _ (Finset.mem_union_left _ (Finset.mem_map_of_mem _ he))
    · exact h _ (Finset.mem_union_right _ (Finset.mem_map_of_mem _ he))
  · rintro ⟨ho,hw⟩ e he
    rcases Finset.mem_union.mp he with e | e
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp e
      obtain ⟨v,w,rfl⟩ := Sym2.mk_surjective x
      exact ho _ hx
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp e
      obtain ⟨v,w,rfl⟩ := Sym2.mk_surjective x
      exact hw _ hx

def PathModel.changeValid {s : WheelFamily G P} {A B : (U ↪ V) → Prop} {t h : U}
    (M : PathModel s U A t h) (hab : ∀ f, A f ↔ B f) : PathModel s U B t h :=
  { M with accepts := fun p => (hab _).mp (M.accepts p), all := fun f hf => M.all f ((hab _).mpr hf) }

def PathModel.extendAnchored [DecidableEq W] {s : WheelFamily G P} {E : Finset (Sym2 U)} {a : G.Dart}
    {u v t h : U} (M : PathModel s U (Anchored a E u v) t h) (g : WheelGluing U W)
    (i : Fin 7) (ht : g.tail = t) (hh : g.head = h) :
    PathModel (s.child i true) W (Anchored a (edgeUnion g E) (g.old u) (g.old v))
      (g.wheel (i.castSucc+1).castSucc) (g.wheel i.castSucc.castSucc) :=
  (M.extend g i ht hh).changeValid fun f => by
    simp only [PathModel.Extended,Anchored,mapsEdges_union,mapsEdges_wheel,Function.Embedding.trans_apply]
    tauto

def baseEmbed (a : G.Dart) (z : G.commonNeighbors a.fst a.snd) : Fin 3 ↪ V where
  toFun := ![a.fst,z.val,a.snd]
  inj' i j h := by
    have hz₁ : a.fst ≠ z.val := (show G.Adj a.fst z.val from z.property.1).ne
    have hz₂ : a.snd ≠ z.val := (show G.Adj a.snd z.val from z.property.2).ne
    fin_cases i <;> fin_cases j <;> simp_all [ne_comm]

def baseModel (a : G.Dart) : PathModel (initialFan a) (Fin 3) (Anchored a baseEdges 0 2) 0 1 where
  embed z := baseEmbed a z.val
  accepts z := by
    refine ⟨rfl,rfl,?_⟩
    simp [MapsEdges,baseEdges,baseEmbed]
    exact ⟨z.val.property.1,z.val.property.2,a.adj⟩
  tail _ := rfl
  head _ := rfl
  occupied z := by
    change ({a.fst,a.snd,z.val.val} : Finset V) = univ.image (baseEmbed a z.val)
    rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide]
    ext v
    simp [baseEmbed,or_comm]
    rfl
  unique := by
    intro z z' he
    exact Subtype.ext (Subtype.ext (congrArg (fun e : Fin 3 ↪ V => e 1) he))
  all f hf := by
    obtain ⟨ht,hv,hE⟩ := hf
    have he₁ : G.Adj (f 0) (f 1) := hE s(0,1) (by simp [baseEdges])
    have he₂ : G.Adj (f 2) (f 1) := hE s(2,1) (by simp [baseEdges])
    let z : G.commonNeighbors a.fst a.snd := ⟨f 1, ht ▸ he₁, hv ▸ he₂⟩
    refine ⟨⟨z,Finset.mem_univ _⟩, DFunLike.ext _ _ ?_⟩
    intro i
    fin_cases i
    · exact ht.symm
    · rfl
    · exact hv.symm

def firstModel (a : G.Dart) (i : Fin 7) :=
  (baseModel a).extendAnchored first i rfl rfl

def doubleModel (a : G.Dart) (i j : Fin 7) :=
  (firstModel a i).extendAnchored (second i) j rfl rfl

def tripleModel (a : G.Dart) (j k : Fin 7) :=
  (doubleModel a 0 j).extendAnchored (third j) k rfl rfl

end
end FractionalTriangleDecomposition.Pinwheel
