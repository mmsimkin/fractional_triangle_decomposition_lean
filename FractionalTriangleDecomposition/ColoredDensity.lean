import FractionalTriangleDecomposition.LayerDensity

/-! # The six colored patterns in Figures 6–11

Only the union of the blue and purple sets enters either rooted extension
bound in Definition 5.16, so we store the red, green and orange vertices.
-/
namespace FractionalTriangleDecomposition.LayerDensity

open RootedDensity

structure ColoredPattern where
  order : ℕ
  size : ℕ
  ends : Fin size → Fin order × Fin order
  red : Finset (Fin order)
  green : Finset (Fin order)
  orange : Fin order
  /-- The sole neighbor of the orange vertex among red and green vertices. -/
  anchor : Fin order

def colored : Fin 6 → ColoredPattern
  | 0 => ⟨17, 33, doubleEnds 2, {9,7}, {0,8,1}, 10, 1⟩
  | 1 => ⟨17, 33, doubleEnds 6, {9,7}, {0,8,6}, 15, 6⟩
  | 2 => ⟨17, 33, doubleEnds 1, {9,7}, {0,8}, 10, 0⟩
  | 3 => ⟨24, 48, tripleEnds 2, {9,7}, {0,8,1,16,10}, 17, 10⟩
  | 4 => ⟨24, 48, tripleEnds 7, {9,7}, {0,8,1,16}, 22, 1⟩
  | 5 => ⟨10, 18, fun k =>
      let e := endpoints 1 0 k
      (Fin.ofNat 10 e.1, Fin.ofNat 10 e.2), {9,7}, ∅, 6, 7⟩

def ColoredPattern.fixed (H : ColoredPattern) := insert H.orange (H.red ∪ H.green)

private def coloredSplit : Fin 6 → ℕ
  | 0 => 69856643486022949296800
  | 1 => 111759662616729736343740
  | 2 => 69856643486022949296860
  | 3 => 2131855575134977996063232421953075
  | 4 => 3410634235129691958389282226640575
  | 5 => 146485562497


/-- Density in the first extension of Definition 5.16, including the empty green set of H₆. -/
theorem green_density (h : Fin 6) (W : Finset (Fin (colored h).order))
    (hW : W ⊆ (colored h).green) :
    (extraEdges (colored h).ends (colored h).red W).card ≤ 2*W.card := by
  have checks : ∀ i : Fin 6, ((colored i).green.powerset.filter fun w =>
    2*w.card < (extraEdges (colored i).ends (colored i).red w).card) = ∅ := by decide +kernel
  by_contra! hbad
  have hmem : W ∈ (colored h).green.powerset.filter (fun w =>
      2*w.card < (extraEdges (colored h).ends (colored h).red w).card) := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hW, hbad⟩
  rw [checks h] at hmem
  exact Finset.notMem_empty W hmem

set_option maxRecDepth 10000 in
private theorem colored_checked :
    ∀ h : Fin 6, admissible (colored h).ends (colored h).fixed
      (fun k => coloredSplit h / 5^k.val % 5) := by decide +kernel

/-- Density in the second extension of Definition 5.16. -/
theorem colored_density (h : Fin 6) (W : Finset (Fin (colored h).order))
    (hW : Disjoint W (colored h).fixed) :
    4*(extraEdges (colored h).ends (colored h).fixed W).card ≤ 11*W.card :=
  bound_of_admissible (colored_checked h) W hW

/-- Extending the red and green vertices to orange requires precisely the marked edge. -/
theorem orange_neighbors (h : Fin 6) :
    ((extraEdges (colored h).ends ((colored h).red ∪ (colored h).green) {(colored h).orange}).image
      (fun k => s(((colored h).ends k).1, ((colored h).ends k).2))) =
      {s((colored h).orange, (colored h).anchor)} := by
  fin_cases h <;> decide +kernel

end FractionalTriangleDecomposition.LayerDensity
