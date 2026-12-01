import FractionalTriangleDecomposition.RootedExtensions
import Mathlib.Tactic

/-! # Counting the extensions through a fixed set of edges in Corollary 4.3 -/

namespace FractionalTriangleDecomposition.Rooted

open Finset
open scoped Classical
noncomputable section

variable {D R : Type*} [Fintype D] [Fintype R]

/-- Given that the injection hits every member of the fixed set, record
the preimage of each of its members. -/
private def preimages {B : Finset R} (f : D ↪ R) (hits : (B : Set R) ⊆ Set.range f) :
    B ↪ D where
  toFun b := (hits b.2).choose
  inj' x y he := Subtype.ext <|
    (hits x.2).choose_spec.symm.trans ((congrArg f he).trans (hits y.2).choose_spec)

omit [Fintype D] [Fintype R] in
private theorem apply_preimages {B : Finset R} (f : D ↪ R)
    (hits : (B : Set R) ⊆ Set.range f) (b : B) : f (preimages f hits b) = b :=
  (hits b.2).choose_spec

/-- Fixing the preimages of t distinct target vertices leaves at most
|R|^(|D|-t) ways to specify the injection. -/
theorem card_embeddings_hitting (B : Finset R) :
    Fintype.card {f : D ↪ R // (B : Set R) ⊆ Set.range f} ≤
      (Fintype.card D).descFactorial B.card * (Fintype.card R) ^ (Fintype.card D - B.card) := by
  let record (f : {f : D ↪ R // (B : Set R) ⊆ Set.range f}) :
      Σ π : B ↪ D, ((Set.range π)ᶜ : Set D) → R :=
    ⟨preimages f.1 f.2, fun d => f.1 d⟩
  have hinj : Function.Injective record := by
    intro f g he
    obtain ⟨he₁, he₂⟩ := Sigma.mk.inj he
    apply Subtype.ext
    ext d
    by_cases hd : d ∈ Set.range (preimages f.1 f.2)
    · obtain ⟨b, rfl⟩ := hd
      rw [apply_preimages, he₁, apply_preimages]
    · let d₁ : ((Set.range (preimages f.1 f.2))ᶜ : Set D) := ⟨d,hd⟩
      let d₂ : ((Set.range (preimages g.1 g.2))ᶜ : Set D) := ⟨d,he₁ ▸ hd⟩
      have hd' : HEq d₁ d₂ := Subtype.heq_iff_coe_eq (by simp [he₁]) |>.2 rfl
      exact congr_heq (x := d₁) (y := d₂) he₂ hd'
  apply (Fintype.card_le_of_injective record hinj).trans_eq
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_compl_set, Fintype.card_range,
    Fintype.card_coe, sum_const, card_univ, Fintype.card_embedding_eq, nsmul_eq_mul, Nat.cast_id]


variable {U V : Type*} [Fintype U] [Fintype V] {S : Finset U}

/-- The host vertices outside the fixed root image that are used by A. -/
def newVertices (φ : S ↪ V) (A : Finset (Sym2 V)) : Finset {v : V // v ∉ Set.range φ} :=
  (A.biUnion Sym2.toFinset).subtype (· ∉ Set.range φ)

omit [Fintype U] [Fintype V] in
theorem card_newVertices_le (φ : S ↪ V) (A : Finset (Sym2 V)) :
    (newVertices φ A).card ≤ 2*A.card := by
  rw [newVertices, card_subtype]
  calc
    _ ≤ _ := card_filter_le _ _
    _ ≤ ∑ e ∈ A, e.toFinset.card := card_biUnion_le
    _ ≤ ∑ _e ∈ A, 2 := sum_le_sum fun e _ => by rw [Sym2.card_toFinset]; split <;> decide
    _ = _ := by simp [Nat.mul_comm]

omit [Fintype V] in
theorem hits_newVertices (H : SimpleGraph U) (φ : S ↪ V) (c : Candidate φ)
    {A : Finset (Sym2 V)} (h : A ⊆ imageEdges H φ c) :
    (newVertices φ A : Set _) ⊆ Set.range c := by
  rintro ⟨v,hv⟩ hvA
  obtain ⟨e, he, hve⟩ := mem_biUnion.mp (mem_subtype.mp hvA)
  obtain ⟨a, _, rfl⟩ := mem_map.mp (h he)
  obtain ⟨u, _, huv⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hve)
  by_cases hu : u ∈ S
  · exact False.elim (hv ⟨⟨u,hu⟩, ((embed_root φ c ⟨u,hu⟩).symm.trans huv)⟩)
  · refine ⟨⟨u,hu⟩, Subtype.ext ?_⟩
    change (if h : u ∈ S then φ ⟨u,h⟩ else (c ⟨u,h⟩).1) = v at huv
    simpa only [dif_neg hu] using huv

/-- The number of injections whose monomial contains A.  The factorial
factor records the choices of preimages of its endpoints. -/
theorem count_through_le (H : SimpleGraph U) (φ : S ↪ V) (A : Finset (Sym2 V)) :
    (univ.filter (fun c : Candidate φ => A ⊆ imageEdges H φ c)).card ≤
      (Fintype.card U - S.card).descFactorial (newVertices φ A).card *
        (Fintype.card V - S.card) ^ (Fintype.card U - S.card - (newVertices φ A).card) := by
  have finish := card_embeddings_hitting (D := {u : U // u ∉ S}) (newVertices φ A)
  have hcD : Fintype.card {u : U // u ∉ S} = Fintype.card U - S.card := by
    change Fintype.card ((S : Set U)ᶜ : Set U) = _
    rw [Fintype.card_compl_set]
    simp
  have hcR : Fintype.card {v : V // v ∉ Set.range φ} = Fintype.card V - S.card := by
    change Fintype.card ((Set.range φ)ᶜ : Set V) = _
    rw [Fintype.card_compl_set, Fintype.card_range, Fintype.card_coe]
  rw [hcD, hcR] at finish
  apply le_trans _ finish
  rw [Fintype.card_of_subtype (univ.filter
    (fun c : Candidate φ => (newVertices φ A : Set _) ⊆ Set.range c)) (by simp)]
  exact card_le_card (fun c hc => mem_filter.mpr ⟨mem_univ _, hits_newVertices H φ c
    (mem_filter.mp hc).2⟩)

/-- The expected derivative indexed by A in the Kim--Vu polynomial. -/
def derivativeMean (H : SimpleGraph U) (φ : S ↪ V) (p : ℝ) (A : Finset (Sym2 V)) : ℝ :=
  ∑ c : Candidate φ, if A ⊆ imageEdges H φ c then p ^ (imageEdges H φ c \ A).card else 0

theorem derivativeMean_eq (H : SimpleGraph U) (φ : S ↪ V) (p : ℝ) (A : Finset (Sym2 V)) :
    derivativeMean H φ p A =
      (univ.filter (fun c : Candidate φ => A ⊆ imageEdges H φ c)).card *
        p ^ ((rootedEdges H S).card - A.card) := by
  unfold derivativeMean
  rw [← sum_filter]
  have hs (c : Candidate φ) (hc : c ∈ univ.filter (fun c : Candidate φ => A ⊆ imageEdges H φ c)) :
      p ^ (imageEdges H φ c \ A).card = p ^ ((rootedEdges H S).card - A.card) := by
    rw [card_sdiff_of_subset (mem_filter.mp hc).2]
    simp [imageEdges]
  rw [sum_congr rfl hs, sum_const, nsmul_eq_mul]

theorem derivativeMean_le (H : SimpleGraph U) (φ : S ↪ V) {p : ℝ} (hp : 0 ≤ p)
    (A : Finset (Sym2 V)) :
    derivativeMean H φ p A ≤
      ((Fintype.card U - S.card).descFactorial (newVertices φ A).card : ℝ) *
        ((Fintype.card V - S.card : ℕ) : ℝ) ^ (Fintype.card U - S.card - (newVertices φ A).card) *
          p ^ ((rootedEdges H S).card - A.card) := by
  rw [derivativeMean_eq]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp _)
  exact_mod_cast count_through_le H φ A

/-- The density hypothesis of Corollary 4.3. -/
def Density (H : SimpleGraph U) (S : Finset U) (α : ℝ) : Prop :=
  ∀ W : Finset U, Disjoint W S →
    ((H.edgeFinset.filter (fun e => e.toFinset ⊆ S ∪ W ∧ ¬e.toFinset ⊆ S)).card : ℝ) ≤
      α * (W.card : ℝ)

omit [Fintype V] in
/-- In a monomial containing A, density forces at least |A|/α free
vertices.  Pull A back through the candidate injection. -/
theorem density_on_support {H : SimpleGraph U} {α : ℝ} (hα : Density H S α) (φ : S ↪ V)
    (c : Candidate φ) (A : Finset (Sym2 V)) (h : A ⊆ imageEdges H φ c) :
    (A.card : ℝ) ≤ α * ((newVertices φ A).card : ℝ) := by
  let W : Finset U := univ.filter (fun u => u ∉ S ∧ embed φ c u ∈ A.biUnion Sym2.toFinset)
  let B := newVertices φ A
  have hd : Disjoint W S := disjoint_left.mpr fun u hu => (mem_filter.mp hu).2.1
  have hcard : W.card = B.card := by
    let freeW : Finset {u : U // u ∉ S} := W.subtype (· ∉ S)
    have hmap : freeW.map c = B := by
      ext v
      constructor
      · rintro hv
        obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
        have hu' := (mem_filter.mp (mem_subtype.mp hu)).2.2
        apply mem_subtype.mpr
        change (if h : (u : U) ∈ S then φ ⟨u,h⟩ else (c ⟨u,h⟩).1) ∈ _ at hu'
        simpa only [dif_neg u.2] using hu'
      · intro hv
        obtain ⟨u, rfl⟩ := hits_newVertices H φ c h hv
        apply mem_map.mpr
        refine ⟨u, mem_subtype.mpr (mem_filter.mpr ⟨mem_univ _, u.2, ?_⟩), rfl⟩
        change (if h : (u : U) ∈ S then φ ⟨u,h⟩ else (c ⟨u,h⟩).1) ∈ _
        simpa only [dif_neg u.2] using (mem_subtype.mp hv)
    rw [← hmap, card_map, card_subtype]
    congr 1
    exact (filter_true_of_mem (fun u hu => (mem_filter.mp hu).2.1)).symm
  let E := H.edgeFinset.filter (fun e => e.toFinset ⊆ S ∪ W ∧ ¬e.toFinset ⊆ S)
  have hsub : A ⊆ E.map (embed φ c).sym2Map := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_map.mp (h he)
    refine mem_map.mpr ⟨a, mem_filter.mpr ⟨(mem_filter.mp ha).1, ?_, (mem_filter.mp ha).2⟩, rfl⟩
    intro u hu
    by_cases hr : u ∈ S
    · exact mem_union_left _ hr
    · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hr, ?_⟩)
      exact mem_biUnion.mpr ⟨_, he, Sym2.mem_toFinset.mpr
        (Sym2.mem_map.mpr ⟨u, Sym2.mem_toFinset.mp hu, rfl⟩)⟩
  rw [← show B.card = _ from rfl, ← hcard]
  apply le_trans _ (hα W hd)
  exact_mod_cast (card_le_card hsub).trans_eq (card_map _)

end
end FractionalTriangleDecomposition.Rooted
