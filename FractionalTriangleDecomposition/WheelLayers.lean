import FractionalTriangleDecomposition.WheelTransfer
import FractionalTriangleDecomposition.WheelIteration

/-! # Successive ordered pinwheels in Section 6.4

The second wheel is rooted at the source edge of the first, with the orientation
in Definition 5.9. Reversing the root orientation accounts for the factor two
in (6.12), (6.15) and (6.21).
-/

namespace FractionalTriangleDecomposition

open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
namespace Pinwheel

def orientedCopies (a : G.Dart) : Finset (Pinwheel G) :=
  Finset.univ.filter (fun ψ => ψ.val 7 = a.fst ∧ ψ.val 0 = a.snd)

def dartEdge (a : G.Dart) : Edge G := ⟨a.edge, a.adj⟩

def sourceDart (ψ : Pinwheel G) (i : Fin 7) : G.Dart :=
  ⟨(ψ.val (i.castSucc + 1).castSucc, ψ.val i.castSucc.castSucc), (ψ.rimEdge i.castSucc).property.symm⟩

omit [Fintype V] in
theorem sourceDart_edge (ψ : Pinwheel G) (i : Fin 7) :
    dartEdge (sourceDart ψ i) = ψ.rimEdge i.castSucc := by
  apply Subtype.ext
  exact Sym2.eq_swap

def layerSign (i : Fin 7) : ℝ := -(Wheel.sign i.castSucc : ℝ)

private theorem rev_seven (i : Fin 7) : 7-i.castSucc-1 = (Fin.rev i).castSucc := by
  exact (by decide : ∀ j : Fin 7, 7-j.castSucc-1 = (Fin.rev j).castSucc) i

private theorem sign_rev (i : Fin 7) : layerSign (Fin.rev i) = layerSign i := by
  have he : Wheel.sign (Fin.rev i).castSucc = Wheel.sign i.castSucc :=
    (by decide : ∀ j : Fin 7, Wheel.sign (Fin.rev j).castSucc = Wheel.sign j.castSucc) i
  simp [layerSign, he]

def signedContribution (δ : Edge G → ℝ) (ψ : Pinwheel G) : ℝ :=
  ∑ i : Fin 7, layerSign i * (δ (ψ.rimEdge i.castSucc) / (copiesOver G (ψ.rimEdge i.castSucc)).card)

private theorem signed_reflected (δ : Edge G → ℝ) (ψ : Pinwheel G) :
    signedContribution δ (ψ.reflected 7) = signedContribution δ ψ := by
  unfold signedContribution
  apply Finset.sum_equiv Fin.revPerm (by simp)
  intro i _
  simp only [Fin.revPerm_apply, sign_rev, rimEdge_reflected, rev_seven]

omit [Fintype V] in
private theorem reflect_ends (ψ : Pinwheel G) :
    (ψ.reflected 7).val 7 = ψ.val 0 ∧ (ψ.reflected 7).val 0 = ψ.val 7 := by
  exact ⟨rfl,rfl⟩

private theorem copies_partition (a : G.Dart) :
    copiesOver G (dartEdge a) = orientedCopies a ∪ orientedCopies a.symm := by
  ext ψ
  rw [mem_copiesOver_iff]
  change (⟨s(ψ.val 7, ψ.val 0), _⟩ : Edge G) = ⟨s(a.fst,a.snd),_⟩ ↔ _
  rw [Subtype.ext_iff]
  rcases a with ⟨⟨u,v⟩,h⟩
  simp [orientedCopies, and_comm]

/-- The sum over both orientations in (6.11) equals twice the sum with
`w₇` sent to the tail and `w₀` sent to the head. -/
theorem discrepancy_adjust_oriented (w : Triangle G → ℝ) (a : G.Dart)
    (hne : (copiesOver G (dartEdge a)).Nonempty) :
    wheelError G (adjust G w) (dartEdge a) =
      2 * ∑ i : Fin 7, layerSign i * ∑ ψ ∈ orientedCopies a,
        wheelError G w (dartEdge (sourceDart ψ i)) /
          (copiesOver G (dartEdge (sourceDart ψ i))).card := by
  let δ := wheelError G w
  have hsum : wheelError G (adjust G w) (dartEdge a) =
      ∑ ψ ∈ copiesOver G (dartEdge a), signedContribution δ ψ := by
    change EdgeAdjustment.discrepancy _ _ _ = _
    rw [discrepancy_adjust_receiving w (dartEdge a) hne]
    simp only [signedContribution]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    let f := fun i : Fin 8 => (Wheel.sign i : ℝ) *
      ∑ ψ ∈ copiesOver G (dartEdge a), δ (ψ.rimEdge i) / (copiesOver G (ψ.rimEdge i)).card
    have h₁ := Finset.sum_erase_add (Finset.univ : Finset (Fin 8)) f (Finset.mem_univ (7 : Fin 8))
    have h₂ := Fin.sum_univ_castSucc f
    have he : (∑ i ∈ Finset.univ.erase (7 : Fin 8), f i) = ∑ j : Fin 7, f j.castSucc := by
      change (∑ i, f i) = _ + f 7 at h₂
      linarith only [h₁,h₂]
    change -(∑ i ∈ Finset.univ.erase (7 : Fin 8), f i) = _
    rw [he]
    simp [f, layerSign]
  have hdis : Disjoint (orientedCopies a) (orientedCopies a.symm) := by
    apply Finset.disjoint_left.mpr
    intro ψ h h'
    exact a.fst_ne_snd ((Finset.mem_filter.mp h).2.1.symm.trans (Finset.mem_filter.mp h').2.1)
  have hs : (∑ ψ ∈ orientedCopies a, signedContribution δ ψ) =
      ∑ ψ ∈ orientedCopies a.symm, signedContribution δ ψ := by
    apply Finset.sum_equiv (reflectEquiv 7)
    · intro ψ
      change ψ ∈ orientedCopies a ↔ (ψ.reflected 7) ∈ orientedCopies a.symm
      simp [orientedCopies, (reflect_ends ψ).1, (reflect_ends ψ).2, and_comm]
    · intro ψ _
      exact (signed_reflected δ ψ).symm
  rw [hsum, copies_partition a, Finset.sum_union hdis, ← hs, ← two_mul]
  congr 1
  unfold signedContribution
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sourceDart_edge]
  rfl

/-- Images of a wheel may meet the previously occupied vertices at its roots.
Every other old vertex must be avoided to form an injective layered copy. -/
def fresh (a : G.Dart) (used : Finset V) (ψ : Pinwheel G) : Prop :=
  Disjoint (used \ {a.fst,a.snd}) (Finset.univ.image ψ.val)

/-- The finite set of extensions at the next step. `P` indexes the preceding
wheel paths, so different paths are counted separately. -/
def children {P : Type*} (paths : Finset P) (root : P → G.Dart)
    (accepts : P → Pinwheel G → Prop) : Finset (P × Pinwheel G) :=
  paths.biUnion fun p => ((orientedCopies (root p)).filter (accepts p)).map
    ⟨fun ψ => (p,ψ), fun _ _ h => congrArg Prod.snd h⟩

theorem sum_children {P : Type*} (paths : Finset P) (root : P → G.Dart)
    (accepts : P → Pinwheel G → Prop) (f : P × Pinwheel G → ℝ) :
    ∑ z ∈ children paths root accepts, f z =
      ∑ p ∈ paths, ∑ ψ ∈ (orientedCopies (root p)).filter (accepts p), f (p,ψ) := by
  classical
  unfold children
  rw [Finset.sum_biUnion]
  · simp only [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext z
    simp
  · intro p _ r _ hpr
    apply Finset.disjoint_left.mpr
    intro z hz hr
    obtain ⟨ψ,_,rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨ψ',_,h⟩ := Finset.mem_map.mp hr
    exact hpr (congrArg Prod.fst h).symm

/-- Each new wheel introduces the denominator at its source edge in (6.14)
and (6.20). -/
def childFactor {P : Type*} (factor : P → ℝ) (i : Fin 7) (z : P × Pinwheel G) : ℝ :=
  factor z.1 / (copiesOver G (dartEdge (sourceDart z.2 i))).card

def branchSum {P : Type*} (paths : Finset P) (root : P → G.Dart)
    (factor : P → ℝ) (accepts : P → Pinwheel G → Prop)
    (i : Fin 7) (δ : Edge G → ℝ) : ℝ :=
  ∑ z ∈ children paths root accepts, childFactor factor i z * δ (dartEdge (sourceDart z.2 i))

/-- Extend any prefix by one wheel and separate the injective and intersecting
extensions. Applied twice, this is the expansion of (6.15) and (6.21) with
the exact signed remainders. -/
theorem expand_layer {P : Type*} (paths : Finset P) (root : P → G.Dart) (factor : P → ℝ)
    (used : P → Finset V) (w : Triangle G → ℝ)
    (hne : ∀ p ∈ paths, (copiesOver G (dartEdge (root p))).Nonempty) :
    (∑ p ∈ paths, factor p * wheelError G (adjust G w) (dartEdge (root p))) =
      2 * ∑ i : Fin 7, layerSign i *
        branchSum paths root factor (fun p => fresh (root p) (used p)) i (wheelError G w) +
      2 * ∑ i : Fin 7, layerSign i *
        branchSum paths root factor (fun p ψ => ¬fresh (root p) (used p) ψ) i (wheelError G w) := by
  simp only [branchSum, sum_children, childFactor]
  rw [← mul_add, ← Finset.sum_add_distrib]
  simp_rw [← mul_add, ← Finset.sum_add_distrib, Finset.sum_filter_add_sum_filter_not]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro p hp
  rw [discrepancy_adjust_oriented w (root p) (hne p hp), Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ψ _
  ring

/-- The collision cost at any layer is the number of discarded extensions
weighted by the previous denominators, as in (6.16) and (6.22). -/
theorem abs_excluded_branch_le {P : Type*} (paths : Finset P) (root : P → G.Dart)
    (factor : P → ℝ) (used : P → Finset V) (δ : Edge G → ℝ)
    (i : Fin 7) {B D : ℝ} (hB : 0 < B) (hD : 0 ≤ D)
    (hcount : ∀ e : Edge G, B ≤ ((copiesOver G e).card : ℝ)) (herr : ∀ e, |δ e| ≤ D) :
    |branchSum paths root factor (fun p ψ => ¬fresh (root p) (used p) ψ) i δ| ≤
      ∑ p ∈ paths, (((orientedCopies (root p)).filter (fun ψ => ¬fresh (root p) (used p) ψ)).card : ℝ)
        * (|factor p| * (D/B)) := by
  rw [branchSum, sum_children]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro p _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  let S := (orientedCopies (root p)).filter (fun ψ => ¬fresh (root p) (used p) ψ)
  have hb (ψ : Pinwheel G) : |childFactor factor i (p,ψ) * δ (dartEdge (sourceDart ψ i))| ≤
      |factor p| * (D/B) := by
    let e := dartEdge (sourceDart ψ i)
    change |factor p / ((copiesOver G e).card : ℝ) * δ e| ≤ _
    rw [div_mul_eq_mul_div, mul_div_assoc, abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg ((copiesOver G e).card) : 0 ≤ ((copiesOver G e).card : ℝ))]
    exact mul_le_mul_of_nonneg_left (div_le_div₀ hD (herr e) hB (hcount e)) (abs_nonneg _)
  convert! Finset.sum_le_sum (s := S) (fun ψ _ => hb ψ) using 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext x
    simp [S]
  · simp [S]

end Pinwheel
end
end FractionalTriangleDecomposition
