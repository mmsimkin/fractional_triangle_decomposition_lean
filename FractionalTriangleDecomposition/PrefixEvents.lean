import FractionalTriangleDecomposition.GadgetPatterns

/-! # Both rooted concentrations of Claim 5.8

The rim vertices of the induced prefix are ordered from `w₇` through
`w₀,…,wₜ₋₁`, with the hub in the last position.
-/

namespace FractionalTriangleDecomposition.Wheel
open Rooted RootedDensity SingleGadgetDensity Finset Filter

def prefixEnds (i : Fin 6) (j : Fin (2*i.val+3)) :
    Fin (i.val+3) × Fin (i.val+3) :=
  if h : j.val < i.val+1 then (⟨j,by omega⟩, ⟨j.val+1,by omega⟩)
  else (⟨i.val+2,by omega⟩, ⟨j.val-(i.val+1),by omega⟩)

def prefixRoot (i : Fin 6) : Finset (Fin (i.val+3)) := {0,1}

def prefixLabel (i : Fin 6) (j : Fin (i.val+3)) : Fin 9 :=
  if j.val = 0 then 7 else if j.val = i.val+2 then 8 else ⟨j.val-1,by omega⟩

private theorem prefix_labels : ∀ (i : Fin 6),
    Function.Injective (prefixLabel i) ∧
    (univ.image (prefixLabel i)) = qLabels (i.val+1) ∧
    ∀ x y, (∃ b, edgeLabel (prefixEnds i) b = s(x,y)) ↔
      pattern.Adj (prefixLabel i x) (prefixLabel i y) := by
  unfold Function.Injective
  decide +kernel

theorem prefix_adjacency (i : Fin 6) (x y : Fin (i.val+3)) :
    (graph (prefixEnds i)).Adj x y ↔ pattern.Adj (prefixLabel i x) (prefixLabel i y) := by
  change ((∃ b, edgeLabel (prefixEnds i) b = s(x,y)) ∧ x ≠ y) ↔ _
  rw [(prefix_labels i).2.2]
  exact ⟨And.left,fun h => ⟨h,fun he => h.ne (congrArg _ he)⟩⟩

private theorem prefix_simple : ∀ i : Fin 6, SimpleLabels (prefixEnds i) := by decide +kernel

private theorem prefix_subsets : ∀ i : Fin 6,
    ((univ \ prefixRoot i).powerset.filter (fun W =>
      11*W.card < 4*(extraEdges (prefixEnds i) (prefixRoot i) W).card)) = ∅ := by decide +kernel

private theorem prefix_sizes : ∀ i : Fin 6, (prefixRoot i).card = 2 ∧
    (extraEdges (prefixEnds i) (prefixRoot i) univ).card = 2*(i.val+1) := by decide +kernel

open scoped Classical unitInterval
noncomputable section

theorem prefix_density (i : Fin 6) : Density (graph (prefixEnds i)) (prefixRoot i) (11/4) := by
  apply density_of_quarter_bound
  intro W hW
  rw [card_graphExtra _ (prefix_simple i)]
  by_contra! hn
  have hmem : W ∈ (univ \ prefixRoot i).powerset.filter (fun T =>
      11*T.card < 4*(extraEdges (prefixEnds i) (prefixRoot i) T).card) :=
    mem_filter.mpr ⟨mem_powerset.mpr (fun x hx => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp hW hx⟩),hn⟩
  rw [prefix_subsets] at hmem
  exact notMem_empty W hmem

theorem prefix_scale (i : Fin 6) (n p : ℝ) :
    scale (graph (prefixEnds i)) (prefixRoot i) n p = n^(i.val+1)*p^(2*(i.val+1)) := by
  rw [scale,card_rootedEdges _ (prefix_simple i),(prefix_sizes i).1,(prefix_sizes i).2,Fintype.card_fin]
  congr 2

theorem q_density (i : Fin 5) : Density pattern (qLabels (i.val+1)) (11/4) := by
  apply density_of_quarter_bound
  intro W hW
  rw [pattern_eq,card_graphExtra _ (by decide : SimpleLabels wheelEnds)]
  exact wheel_q_density i W hW

theorem q_scale (i : Fin 5) (n p : ℝ) :
    scale pattern (qLabels (i.val+1)) n p = n^(6-i.val)*p^(13-2*i.val) := by
  rw [scale,pattern_eq,card_rootedEdges _ (by decide : SimpleLabels wheelEnds)]
  fin_cases i <;> congr 1

/-- Items (8) and (9) hold simultaneously over all injections of their roots. -/
theorem prefixCounts_whp (law : ExtensionLaw) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (p : ℕ → I) (hp : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-(4/11:ℝ)+ε) ≤ (p n:ℝ)) :
    WithHighProbability p (fun n G =>
      (∀ (i : Fin 5) (φ : qLabels (i.val+1) ↪ Fin n),
        |(count pattern G φ : ℝ) - (n:ℝ)^(6-i.val)*(p n:ℝ)^(13-2*i.val)| ≤
          (n:ℝ)^(-ε/6)*((n:ℝ)^(6-i.val)*(p n:ℝ)^(13-2*i.val))) ∧
      (∀ (i : Fin 6) (φ : prefixRoot i ↪ Fin n),
        |(count (graph (prefixEnds i)) G φ : ℝ) - (n:ℝ)^(i.val+1)*(p n:ℝ)^(2*(i.val+1))| ≤
          (n:ℝ)^(-ε/6)*((n:ℝ)^(i.val+1)*(p n:ℝ)^(2*(i.val+1))))) := by
  have hbound : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-1/(11/4:ℝ)+ε) ≤ (p n:ℝ) := by
    convert hp using 4; norm_num
  have h₁ := WithHighProbability.forall_finite (p := p) fun i : Fin 5 =>
    law pattern _ (11/4) ε (by norm_num) (q_density i) hε hε' p hbound
  have h₂ := WithHighProbability.forall_finite (p := p) fun i : Fin 6 =>
    law _ _ (11/4) ε (by norm_num) (prefix_density i) hε hε' p hbound
  apply (h₁.and h₂).mono
  filter_upwards with n
  rintro G ⟨h₁,h₂⟩
  constructor
  · intro i φ
    simpa only [q_scale,Fintype.card_fin] using (h₁ i).counts φ
  · intro i φ
    simpa only [prefix_scale,Fintype.card_fin] using (h₂ i).counts φ

end
end FractionalTriangleDecomposition.Wheel
