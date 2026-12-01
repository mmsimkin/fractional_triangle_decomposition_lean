import FractionalTriangleDecomposition.GluedEmbeddings

/-! # Reindexing injective wheel paths by full label embeddings -/

namespace FractionalTriangleDecomposition.Pinwheel
open Finset
open scoped Classical
noncomputable section

universe u
variable {V P : Type u} [Fintype V] {G : SimpleGraph V}
variable {U W : Type*} [Fintype U] [Fintype W]

theorem mem_child_true (s : WheelFamily G P) (i : Fin 7) (z : P × Pinwheel G) :
    z ∈ (s.child i true).paths ↔ z.1 ∈ s.paths ∧ z.2 ∈ orientedCopies (s.root z.1) ∧
      fresh (s.root z.1) (s.used z.1) z.2 := by
  rcases z with ⟨p,ψ⟩
  constructor
  · intro h
    obtain ⟨k,hk,hz⟩ := Finset.mem_biUnion.mp h
    obtain ⟨j,hj,e⟩ := Finset.mem_map.mp hz
    change (k,j) = (p,ψ) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨hk,(Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2⟩
  · rintro ⟨hp,hψ,hfresh⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨p,hp,Finset.mem_map.mpr ⟨ψ,Finset.mem_filter.mpr ⟨hψ,hfresh⟩,rfl⟩⟩

/-- A full embedding on the pattern labels encodes a valid path uniquely.
The root labels mark the oriented source edge of its final wheel. -/
structure PathModel (s : WheelFamily G P) (U : Type*) [Fintype U]
    (valid : (U ↪ V) → Prop) (t h : U) where
  embed : s.paths → U ↪ V
  accepts : ∀ p, valid (embed p)
  tail : ∀ p, embed p t = (s.root p.val).fst
  head : ∀ p, embed p h = (s.root p.val).snd
  occupied : ∀ p, s.used p.val = Finset.univ.image (embed p)
  unique : Function.Injective embed
  all : ∀ f, valid f → ∃ p, embed p = f

namespace PathModel

variable {s : WheelFamily G P} {valid : (U ↪ V) → Prop} {t h : U}
variable (M : PathModel s U valid t h)

include M in
/-- Counts with a fixed ordered source are counts of label embeddings
with two additional fixed labels. -/
theorem sourceCount_eq (u v : V) : s.sourceCount false (u,v) =
    (Finset.univ.filter (fun f : U ↪ V => valid f ∧ f t = u ∧ f h = v)).card := by
  unfold WheelFamily.sourceCount
  apply Finset.card_bij (fun p hp => M.embed ⟨p,(Finset.mem_filter.mp hp).1⟩)
  · intro p hp
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.accepts _, ?_, ?_⟩
    · exact (M.tail ⟨p,hs⟩).trans (congrArg Prod.fst he)
    · exact (M.head ⟨p,hs⟩).trans (congrArg Prod.snd he)
  · intro p hp p' hp' he
    exact congrArg Subtype.val (M.unique he)
  · intro f hf
    obtain ⟨_,hv,ht,hh⟩ := Finset.mem_filter.mp hf
    obtain ⟨p,rfl⟩ := M.all f hv
    have he : (s.ends false p.val).toProd = (u,v) :=
      Prod.ext ((M.tail p).symm.trans ht) ((M.head p).symm.trans hh)
    exact ⟨p.val,Finset.mem_filter.mpr ⟨p.property,he⟩,rfl⟩

variable (g : WheelGluing U W) (i : Fin 7)

/-- The enlarged acceptance predicate is the previous acceptance predicate
together with the eight faces of the newly glued wheel. -/
def Extended (f : W ↪ V) : Prop :=
  valid (g.old.trans f) ∧ ∀ j, G.IsNClique 3 ((Wheel.face j).map (g.wheel.trans f))

def previous (z : (s.child i true).paths) : s.paths :=
  ⟨z.val.1, ((mem_child_true s i _).mp z.property).1⟩

variable (ht : g.tail = t) (hh : g.head = h)

omit [Fintype W] in
include ht hh in
private theorem glued_roots (z : (s.child i true).paths) :
    M.embed (previous i z) g.tail = z.val.2.val 7 ∧
    M.embed (previous i z) g.head = z.val.2.val 0 := by
  have ho := (Finset.mem_filter.mp ((mem_child_true s i _).mp z.property).2.1).2
  rw [ht, hh]
  exact ⟨(M.tail _).trans ho.1.symm, (M.head _).trans ho.2.symm⟩

omit [Fintype W] in
include ht hh in
private theorem glued_fresh (z : (s.child i true).paths) :
    Disjoint ((univ.image (M.embed (previous i z))) \ {M.embed (previous i z) g.tail,M.embed (previous i z) g.head})
      (univ.image z.val.2.val) := by
  simp only [ht,hh,M.tail,M.head, ← M.occupied]
  exact ((mem_child_true s i _).mp z.property).2.2

def assembled (z : (s.child i true).paths) : W ↪ V :=
  g.glue (M.embed (previous i z)) z.val.2.val
    (glued_roots M g i ht hh z).1 (glued_roots M g i ht hh z).2 (glued_fresh M g i ht hh z)

omit [Fintype W] in
theorem assembled_old (z : (s.child i true).paths) :
    g.old.trans (M.assembled g i ht hh z) = M.embed (previous i z) :=
  DFunLike.ext _ _ (fun x => g.assemble_old _ _ x)

omit [Fintype W] in
theorem assembled_wheel (z : (s.child i true).paths) :
    g.wheel.trans (M.assembled g i ht hh z) = z.val.2.val :=
  DFunLike.ext _ _ (fun x => g.assemble_wheel _ _ (glued_roots M g i ht hh z).1 (glued_roots M g i ht hh z).2 x)

def extend : PathModel (s.child i true) W (Extended (valid := valid) (G := G) g)
    (g.wheel (i.castSucc+1).castSucc) (g.wheel i.castSucc.castSucc) where
  embed := M.assembled g i ht hh
  accepts z := by
    unfold Extended
    rw [M.assembled_old, M.assembled_wheel]
    exact ⟨M.accepts _,z.val.2.property⟩
  tail z := congrArg (fun e : Fin 9 ↪ V => e _) (M.assembled_wheel g i ht hh z)
  head z := congrArg (fun e : Fin 9 ↪ V => e _) (M.assembled_wheel g i ht hh z)
  occupied z := by
    change s.used z.val.1 ∪ univ.image z.val.2.val = univ.image (M.assembled g i ht hh z)
    rw [show s.used z.val.1 = _ from M.occupied (previous i z),
      ← M.assembled_old g i ht hh z, ← M.assembled_wheel g i ht hh z]
    ext x
    simp only [mem_union,mem_image,mem_univ,true_and,Function.Embedding.trans_apply]
    constructor
    · rintro (⟨u,rfl⟩ | ⟨j,rfl⟩)
      · exact ⟨g.old u,rfl⟩
      · exact ⟨g.wheel j,rfl⟩
    · rintro ⟨y,rfl⟩
      rcases g.cover y with ⟨u,rfl⟩ | ⟨j,rfl⟩
      · exact Or.inl ⟨u,rfl⟩
      · exact Or.inr ⟨j,rfl⟩
  unique := by
    intro z z' he
    apply Subtype.ext
    apply Prod.ext
    · have eq := congrArg (fun f => g.old.trans f) he
      rw [M.assembled_old, M.assembled_old] at eq
      exact congrArg Subtype.val (M.unique eq)
    · apply Subtype.ext
      have eq := congrArg (fun f => g.wheel.trans f) he
      simpa only [M.assembled_wheel] using eq
  all f hf := by
    obtain ⟨hv,hfaces⟩ := hf
    obtain ⟨p,hp⟩ := M.all _ hv
    let ψ : Pinwheel G := ⟨g.wheel.trans f,hfaces⟩
    have ht' : (s.root p.val).fst = f (g.old g.tail) := by rw [← M.tail p,hp,ht]; rfl
    have hh' : (s.root p.val).snd = f (g.old g.head) := by rw [← M.head p,hp,hh]; rfl
    have hψ : (p.val,ψ) ∈ (s.child i true).paths := by
      refine (mem_child_true s i _).mpr ⟨p.property, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (congrArg f g.joinTail).symm.trans ht'.symm, (congrArg f g.joinHead).symm.trans hh'.symm⟩
      · unfold fresh
        rw [ht',hh',M.occupied p,hp]
        exact g.fresh_restrictions f
    let z : (s.child i true).paths := ⟨(p.val,ψ),hψ⟩
    refine ⟨z, DFunLike.ext _ _ ?_⟩
    intro x
    rcases g.cover x with ⟨u,rfl⟩ | ⟨j,rfl⟩
    · have h := congrArg (fun e : U ↪ V => e u) (assembled_old M g i ht hh z)
      exact h.trans (congrArg (fun e : U ↪ V => e u) hp)
    · exact congrArg (fun e : Fin 9 ↪ V => e j) (assembled_wheel M g i ht hh z)

end PathModel
end
end FractionalTriangleDecomposition.Pinwheel
