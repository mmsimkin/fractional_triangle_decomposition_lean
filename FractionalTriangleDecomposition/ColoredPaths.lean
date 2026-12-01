import FractionalTriangleDecomposition.ColoredRelative
import FractionalTriangleDecomposition.PrefixExtensions
import FractionalTriangleDecomposition.FixedSource
import FractionalTriangleDecomposition.GreenTypicality

/-! # Colored extension counts for the exceptional wheel paths in Section 6.4 -/

namespace FractionalTriangleDecomposition.Pinwheel

open Finset Rooted
open scoped Classical
noncomputable section
universe u
variable {V P : Type u} [Fintype V] {G : SimpleGraph V}
variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The red and green restriction of a full embedding. -/
def colorRestrict (S : Finset U) (f : U ↪ V) : S ↪ V := (Function.Embedding.subtype _).trans f

/-- An orange vertex has a single neighbor in the prefix. Fixing its image
at any unused neighbor gives exactly one rooted-count fiber. -/
theorem colored_model_deviation {s : WheelFamily G P} {a : G.Dart} {H : SimpleGraph U}
    {u v t h : U} (M : PathModel s U (fun f => f u = a.fst ∧ f v = a.snd ∧ Preserves H G f) t h)
    (S : Finset U) (anchor orange : U) (hu : u ∈ S) (hv : v ∈ S) (ha : anchor ∈ S)
    (ho : orange ∉ S) (horange : ∀ y ∈ S, H.Adj y orange → y = anchor)
    (flip : Bool) (hdir : (if flip then (h,t) else (t,h)) = (anchor,orange))
    {C τ : ℝ} (hC : 0 ≤ C) (hτ : 0 ≤ τ) (hsmall : τ ≤ 1/2)
    (hsize : ∀ z, (S.card:ℝ) ≤ τ*G.degree z)
    (hcounts : ∀ φ : ↥(insert orange S) ↪ V, |(count H G φ : ℝ) - C| ≤ τ*C) :
    min (s.countDeviation false) (s.countDeviation true) ≤ 16*τ*s.paths.card := by
  let : DecidableEq (↥S ↪ V) := Classical.decEq _
  apply (show min (s.countDeviation false) (s.countDeviation true) ≤ s.countDeviation flip by
    cases flip <;> simp).trans
  by_cases hpaths : s.paths.Nonempty
  swap
  · have he := not_nonempty_iff_eq_empty.mp hpaths
    simp [WheelFamily.countDeviation,WheelFamily.expectedOnStar,WheelFamily.neighborMean,
      WheelFamily.sourceCount,he]
  let emb (p : P) : U ↪ V := if hp : p ∈ s.paths then M.embed ⟨p,hp⟩
    else M.embed ⟨hpaths.choose,hpaths.choose_spec⟩
  have hem (p : P) (hp : p ∈ s.paths) : emb p = M.embed ⟨p,hp⟩ := dif_pos hp
  let pre := fun p => colorRestrict S (emb p)
  let greens := s.paths.image pre
  let center := fun g : S ↪ V => g ⟨anchor,ha⟩
  let taken := fun g : S ↪ V => univ.map g
  have hin (p : P) (hp : p ∈ s.paths) : pre p ∈ greens := mem_image_of_mem pre hp
  have hends (p : P) (hp : p ∈ s.paths) :
      ((s.ends flip p).fst,(s.ends flip p).snd) = (emb p anchor,emb p orange) := by
    have ht := M.tail ⟨p,hp⟩
    have hh := M.head ⟨p,hp⟩
    rw [hem p hp]
    cases flip <;> simp only [Bool.false_eq_true, if_false,if_true, Prod.mk.injEq] at hdir
    · obtain ⟨rfl,rfl⟩ := hdir
      exact Prod.ext ht.symm hh.symm
    · obtain ⟨rfl,rfl⟩ := hdir
      exact Prod.ext hh.symm ht.symm
  apply s.colored_relative flip pre greens center taken hC hτ hsmall hin
  · intro p hp
    exact congrArg Prod.fst (hends p hp)
  · intro g _
    simpa [taken] using hsize (center g)
  · intro g _ x hx
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp,hg,he⟩ := mem_filter.mp hp
    obtain ⟨y,_,hy⟩ := mem_map.mp hx
    have hy' : emb p y.val = x := by change pre p y = x; rw [hg,hy]
    have he' : emb p orange = x := (congrArg Prod.snd (hends p hp)).symm.trans he
    exact ho ((emb p).injective (hy'.trans he'.symm) ▸ y.property)
  · intro g hg x hx hx'
    have fresh : x ∉ Set.range g := by
      rintro ⟨z,rfl⟩
      exact hx' (mem_map_of_mem g (mem_univ z))
    let φ := addRoot g orange x fresh
    obtain ⟨p₀,hp₀,hg₀⟩ := mem_image.mp hg
    have h₀ := M.accepts ⟨p₀,hp₀⟩
    rw [← hem p₀ hp₀] at h₀
    have hbase (z : S) : emb p₀ z.val = g z := DFunLike.congr_fun hg₀ z
    have valid : RootValid H G φ := by
      apply addRoot_valid _ _ _ ?_ ?_
      · intro b c hbc
        rw [← hbase b, ← hbase c]
        exact h₀.2.2 _ _ hbc
      · intro z hz
        have he : z = ⟨anchor,ha⟩ := Subtype.ext (horange _ z.property hz)
        rw [he]
        exact (G.mem_neighborFinset _ _).mp hx
    have eqc : s.colorFiber flip pre g x = count H G φ := by
      rw [count_eq_full H G φ valid]
      apply Finset.card_bij (fun p _ => emb p)
      · intro p hp
        obtain ⟨hp,hg,he⟩ := mem_filter.mp hp
        have hpres := (M.accepts ⟨p,hp⟩).2.2
        rw [← hem p hp] at hpres
        refine mem_filter.mpr ⟨mem_univ _, (addRoot_agree g ho x fresh _).2 ⟨?_,?_⟩,hpres⟩
        · exact fun z => DFunLike.congr_fun hg z
        · exact (congrArg Prod.snd (hends p hp)).symm.trans he
      · intro p hp q hq he
        rw [hem p (mem_filter.mp hp).1, hem q (mem_filter.mp hq).1] at he
        exact congrArg Subtype.val (M.unique he)
      · intro f hf
        obtain ⟨_,hf,hpres⟩ := mem_filter.mp hf
        obtain ⟨hr,hx₁⟩ := (addRoot_agree g ho x fresh f).1 hf
        have hu' : f u = a.fst := (hr ⟨u,hu⟩).trans ((hbase ⟨u,hu⟩).symm.trans h₀.1)
        have hv' : f v = a.snd := (hr ⟨v,hv⟩).trans ((hbase ⟨v,hv⟩).symm.trans h₀.2.1)
        obtain ⟨p,rfl⟩ := M.all f ⟨hu',hv',hpres⟩
        refine ⟨p.val,mem_filter.mpr ⟨p.property,?_,?_⟩,hem _ p.property⟩
        · apply DFunLike.ext
          intro z
          change emb p.val z.val = g z
          rw [hem _ p.property]
          exact hr z
        · exact (congrArg Prod.snd (hends _ p.property)).trans
            ((DFunLike.congr_fun (hem _ p.property) orange).trans hx₁)
    simpa only [eqc] using hcounts φ

end
end FractionalTriangleDecomposition.Pinwheel
