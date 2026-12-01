import FractionalTriangleDecomposition.OneWheelCancellation

/-! # The single-wheel term in the common-neighbor discrepancy

The case `i = 7` of (6.12) has one source endpoint fixed at `u`. Removing
wheels meeting `v` gives precisely the labelled extensions of the graph
`H₆` with `u,v,x` fixed. Vertex balance cancels the remaining leading term.
-/

namespace FractionalTriangleDecomposition

open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}
namespace Pinwheel

/-- The oriented root `(u,z)` of a first-layer wheel. -/
def fanRoot (a : G.Dart) (z : G.commonNeighbors a.fst a.snd) : G.Dart :=
  ⟨(a.fst, z.val), z.property.1⟩

/-- The disjoint union of wheels rooted at `(u,z)` for `z` in the mutual
neighborhood of `u,v`. The choice of `z` is retained by its label `0`. -/
def fanCopies (a : G.Dart) : Finset (Pinwheel G) :=
  Finset.univ.filter fun ψ => ψ.val 7 = a.fst ∧ G.Adj a.snd (ψ.val 0)

/-- Adding the vertex `v` of `H₆` is injective exactly for these wheels. -/
def avoiding (a : G.Dart) :=
  (fanCopies a).filter fun ψ => ∀ j : Fin 9, ψ.val j ≠ a.snd

def h6Extensions (a : G.Dart) (x : V) :=
  (avoiding a).filter fun ψ => ψ.val 6 = x

theorem discrepancyAt_balanced (w : Triangle G → ℝ) (hbal : VertexBalanced G w) (u : V) :
    ∑ x ∈ G.neighborFinset u, discrepancyAt (wheelError G w) u x = 0 := by
  rw [← sum_discrepancy_neighbors G w hbal u]
  apply Finset.sum_congr rfl
  intro x hx
  have h : G.Adj u x := by simpa using hx
  rw [discrepancyAt, dif_pos h]
  change (∑ t ∈ incidentTriangles G ⟨s(u,x),h⟩, w t) - 1 = _
  rw [← pairTriangles_of_adj G h]
  rfl

theorem hub_source (δ : Edge G → ℝ) (a : G.Dart) (ψ : Pinwheel G) (hψ : ψ ∈ fanCopies a) :
    δ (ψ.rimEdge 6) = discrepancyAt δ a.fst (ψ.val 6) := by
  obtain ⟨h7, _⟩ := (Finset.mem_filter.mp hψ).2
  have hadj : G.Adj (ψ.val 7) (ψ.val 6) := (ψ.rimEdge 6).property.symm
  rw [← h7, discrepancyAt, dif_pos hadj]
  apply congrArg δ
  apply Subtype.ext
  exact Sym2.eq_swap

/-- The source discrepancy is constant in each of the fibers of the
`H₆` extension count. -/
theorem sum_avoiding_eq (δ : Edge G → ℝ) (a : G.Dart) :
    (∑ ψ ∈ avoiding a, δ (ψ.rimEdge 6)) =
      ∑ x ∈ (G.neighborFinset a.fst).erase a.snd,
        ((h6Extensions a x).card : ℝ) * discrepancyAt δ a.fst x := by
  have hx (ψ : Pinwheel G) (hm : ψ ∈ avoiding a) :
      ψ.val 6 ∈ (G.neighborFinset a.fst).erase a.snd := by
    obtain ⟨hf, havoid⟩ := Finset.mem_filter.mp hm
    have hroot := (Finset.mem_filter.mp hf).2.1
    apply Finset.mem_erase.mpr
    refine ⟨havoid 6, ?_⟩
    rw [SimpleGraph.mem_neighborFinset, ← hroot]
    exact (ψ.rimEdge 6).property.symm
  rw [← Finset.sum_fiberwise_of_maps_to hx]
  apply Finset.sum_congr rfl
  intro x _
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro ψ hψ
  obtain ⟨ha, heq⟩ := Finset.mem_filter.mp hψ
  rw [hub_source δ a ψ (Finset.mem_filter.mp ha).1, heq]

/-- The normalized term `δ(u,v;7)` before (6.13). The assumptions are the
count with fixed `u,v,x`, the exceptional wheels, the root count, and vertex
balance. `P` is the expected `H₆` count `n⁷p¹⁶`. -/
theorem h6_cancellation (a : G.Dart) (w : Triangle G → ℝ) (hbal : VertexBalanced G w)
    {D P τ B U R : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P) (hτ : 0 ≤ τ) (hU : 0 ≤ U)
    (hδ : ∀ e, |wheelError G w e| ≤ D)
    (hclose : ∀ x ∈ (G.neighborFinset a.fst).erase a.snd,
      |((h6Extensions a x).card : ℝ) - P| ≤ τ * P)
    (hbad : (((fanCopies a \ avoiding a).card : ℕ) : ℝ) ≤ B)
    (hrecip : ∀ f, |((copiesOver G f).card : ℝ)⁻¹ - U| ≤ R) :
    |∑ ψ ∈ fanCopies a, wheelError G w (ψ.rimEdge 6) /
      (copiesOver G (ψ.rimEdge 6)).card| ≤
      U * (P*D + G.degree a.fst * (τ*P*D) + B*D) + (fanCopies a).card * (R*D) := by
  let δ := wheelError G w
  have htrunc : |∑ x ∈ (G.neighborFinset a.fst).erase a.snd, discrepancyAt δ a.fst x| ≤ D := by
    have hmem : a.snd ∈ G.neighborFinset a.fst := by simp
    have hsum := Finset.sum_erase_add (G.neighborFinset a.fst) (discrepancyAt δ a.fst) hmem
    rw [discrepancyAt_balanced w hbal] at hsum
    rw [eq_neg_of_add_eq_zero_left hsum, abs_neg, discrepancyAt, dif_pos a.adj]
    exact hδ _
  have hgood : |∑ ψ ∈ avoiding a, δ (ψ.rimEdge 6)| ≤ P*D + G.degree a.fst * (τ*P*D) := by
    rw [sum_avoiding_eq δ a]
    apply (weighted_sum_le _ _ _ hclose (fun x hx => ?_)).trans
    · rw [abs_of_nonneg hP]
      apply add_le_add (mul_le_mul_of_nonneg_left htrunc hP)
      have hc : ((G.neighborFinset a.fst).erase a.snd).card ≤ G.degree a.fst := by
        simp
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    · have hx' : G.Adj a.fst x := by simpa using (Finset.mem_erase.mp hx).2
      rw [discrepancyAt, dif_pos hx']
      exact hδ _
  have hex : |∑ ψ ∈ fanCopies a \ avoiding a, δ (ψ.rimEdge 6)| ≤ B*D := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ψ ∈ fanCopies a \ avoiding a, D := Finset.sum_le_sum (fun ψ _ => hδ _)
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hbad hD
  have hall : |∑ ψ ∈ fanCopies a, δ (ψ.rimEdge 6)| ≤ P*D + G.degree a.fst * (τ*P*D) + B*D := by
    rw [← Finset.sum_sdiff (Finset.filter_subset (fun ψ : Pinwheel G => ∀ j, ψ.val j ≠ a.snd)
      (fanCopies a))]
    exact (abs_add_le _ _).trans ((add_le_add hex hgood).trans_eq (add_comm _ _))
  simp_rw [div_eq_mul_inv, mul_comm (wheelError G w _)]
  apply (weighted_sum_le _ _ _ (fun ψ _ => hrecip (ψ.rimEdge 6)) (fun ψ _ => hδ _)).trans
  rw [abs_of_nonneg hU]
  exact add_le_add (mul_le_mul_of_nonneg_left hall hU) le_rfl

private theorem root_zero_mem (a : G.Dart) (ψ : Pinwheel G) (hψ : ψ ∈ fanCopies a) :
    ψ.val 0 ∈ commonVertices (G := G) a.fst a.snd := by
  obtain ⟨h7, hv⟩ := (Finset.mem_filter.mp hψ).2
  apply Set.mem_toFinset.mpr
  rw [← h7]
  exact ⟨(ψ.rimEdge 7).property, hv⟩

private def edgeAt (a : G.Dart) (z : V)
    (hz : z ∈ commonVertices (G := G) a.fst a.snd) : Edge G :=
  ⟨s(a.fst,z), (Set.mem_toFinset.mp hz : z ∈ G.commonNeighbors a.fst a.snd).1⟩

/-- Partition a subset of the receiving fan by the common neighbor at its
label `0`. This estimate retains the roots in either orientation, as in
item (6). -/
private theorem card_fan_filter_le (a : G.Dart) (Q : Pinwheel G → Prop) [DecidablePred Q] (M : ℝ)
    (hM : ∀ z (hz : z ∈ commonVertices (G := G) a.fst a.snd),
      (((copiesOver G (edgeAt a z hz)).filter Q).card : ℝ) ≤ M) :
    (((fanCopies a).filter Q).card : ℝ) ≤
      (commonVertices (G := G) a.fst a.snd).card * M := by
  let S := (fanCopies a).filter Q
  have hm (ψ : Pinwheel G) (hs : ψ ∈ S) : ψ.val 0 ∈ commonVertices (G := G) a.fst a.snd :=
    root_zero_mem a ψ (Finset.mem_filter.mp hs).1
  calc
    _ = ∑ ψ ∈ S, (1 : ℝ) := by simp [S]
    _ = ∑ z ∈ commonVertices (G := G) a.fst a.snd, ∑ ψ ∈ S with ψ.val 0 = z, (1 : ℝ) :=
      (Finset.sum_fiberwise_of_maps_to hm _).symm
    _ ≤ ∑ _z ∈ commonVertices (G := G) a.fst a.snd, M := by
      apply Finset.sum_le_sum
      intro z hz
      have hs : (S.filter fun ψ => ψ.val 0 = z) ⊆ (copiesOver G (edgeAt a z hz)).filter Q := by
        intro ψ hp
        obtain ⟨hf, h0⟩ := Finset.mem_filter.mp hp
        obtain ⟨hfan, hQ⟩ := Finset.mem_filter.mp hf
        have h7 := (Finset.mem_filter.mp hfan).2.1
        apply Finset.mem_filter.mpr
        refine ⟨(mem_copiesOver_iff _ _).mpr (Subtype.ext ?_), hQ⟩
        change s(ψ.val 7,ψ.val 0) = s(a.fst,z)
        rw [h7,h0]
      simpa using (Nat.cast_le.mpr (Finset.card_le_card hs)).trans (hM z hz)
    _ = _ := by simp

/-- A concrete count bound for the exceptional wheels and for their union
over the mutual neighborhood. -/
theorem fan_counts (a : G.Dart) {m τ k : ℝ} (hm : 0 ≤ m) (hτ : 0 ≤ τ)
    (hk : ((commonVertices (G := G) a.fst a.snd).card : ℝ) ≤ k)
    (hroot : ∀ e : Edge G, ((copiesOver G e).card : ℝ) ≤ m)
    (havoid : ∀ (e : Edge G) (x : V), x ∉ e.val.toFinset →
      (((copiesOver G e).filter fun ψ => ∃ j, ψ.val j = x).card : ℝ) ≤ τ*m) :
    ((fanCopies a).card : ℝ) ≤ k*m ∧
      (((fanCopies a \ avoiding a).card : ℕ) : ℝ) ≤ k*(τ*m) := by
  constructor
  · have hf := card_fan_filter_le a (fun _ => True) m (fun z hz => by simpa using hroot (edgeAt a z hz))
    simpa using hf.trans (mul_le_mul_of_nonneg_right hk hm)
  · let Q : Pinwheel G → Prop := fun ψ => ∃ j, ψ.val j = a.snd
    have heq : fanCopies a \ avoiding a = (fanCopies a).filter Q := by
      ext ψ
      simp [avoiding, Q]
      tauto
    rw [heq]
    apply (card_fan_filter_le a Q (τ*m) ?_).trans (mul_le_mul_of_nonneg_right hk (mul_nonneg hτ hm))
    intro z hz
    apply havoid
    have hzv := (Set.mem_toFinset.mp hz : z ∈ G.commonNeighbors a.fst a.snd).2.ne
    simp [edgeAt, Sym2.toFinset_mk_eq, a.fst_ne_snd.symm, hzv]

/-- Bound used for the `i = 7` term of (6.12), with absolute constants.
Here `m = 2n⁷p¹⁵`, `P = n⁷p¹⁶`, `d = np²` and `τ = n^(-ε/7)`. -/
theorem h6_term_le (a : G.Dart) (w : Triangle G → ℝ) (hbal : VertexBalanced G w)
    {D P τ η m d : ℝ} (hm : 0 < m) (hD : 0 ≤ D) (hP : 0 ≤ P) (hτ : 0 ≤ τ)
    (hη : η ≤ 1/2) (hητ : η ≤ τ)
    (hδ : ∀ e, |wheelError G w e| ≤ D)
    (hcount : ∀ e, |((copiesOver G e).card : ℝ)-m| ≤ η*m)
    (havoid : ∀ (e : Edge G) (x : V), x ∉ e.val.toFinset →
      (((copiesOver G e).filter fun ψ => ∃ j, ψ.val j = x).card : ℝ) ≤ τ*((copiesOver G e).card : ℝ))
    (hk : ((commonVertices (G := G) a.fst a.snd).card : ℝ) ≤ 2*d)
    (hclose : ∀ x ∈ (G.neighborFinset a.fst).erase a.snd,
      |((h6Extensions a x).card : ℝ) - P| ≤ τ * P)
    (hscale : P ≤ m*d*τ) (hdeg : G.degree a.fst * P ≤ m*d) :
    |∑ ψ ∈ fanCopies a, wheelError G w (ψ.rimEdge 6) / (copiesOver G (ψ.rimEdge 6)).card| ≤
      14*d*τ*D := by
  have hupper (e : Edge G) : ((copiesOver G e).card : ℝ) ≤ 2*m := by
    have h := (abs_le.mp (hcount e)).2
    nlinarith [mul_le_mul_of_nonneg_right hη hm.le]
  obtain ⟨hfan, hbad⟩ := fan_counts a (by positivity : 0 ≤ 2*m) hτ hk hupper (fun e x hx =>
    (havoid e x hx).trans (mul_le_mul_of_nonneg_left (hupper e) hτ))
  have hrecip (e : Edge G) : |((copiesOver G e).card : ℝ)⁻¹ - m⁻¹| ≤ 2*τ/m :=
    (reciprocal_count_error hm hη (hcount e)).trans
      (div_le_div_of_nonneg_right (by linarith) hm.le)
  apply (h6_cancellation a w hbal hD hP hτ (inv_nonneg.mpr hm.le) hδ hclose hbad hrecip).trans
  have h₁ := mul_le_mul_of_nonneg_right hscale hD
  have h₂ := mul_le_mul_of_nonneg_right hdeg (mul_nonneg hτ hD)
  have h₃ := mul_le_mul_of_nonneg_right hfan (show 0 ≤ (2*τ/m)*D by positivity)
  have hmain : P*D + (G.degree a.fst : ℝ)*(τ*P*D) + 2*d*(τ*(2*m))*D ≤ 6*m*d*τ*D := by
    linarith only [h₁,h₂]
  calc
    _ ≤ m⁻¹ * (6*m*d*τ*D) + 2*d*(2*m)*((2*τ/m)*D) :=
      add_le_add (mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr hm.le)) h₃
    _ = _ := by field_simp; ring

end Pinwheel
end
end FractionalTriangleDecomposition
