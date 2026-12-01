import FractionalTriangleDecomposition.RootedDensity

/-! # Finite density calculations for the glued wheels

These are the deterministic checks in Claims 5.11 and 5.15. The entries of
the two certificate tables are base-five integers. Digit k is the share of
edge k allocated to its first endpoint, in units of a quarter edge.
-/

namespace FractionalTriangleDecomposition.LayerDensity

open RootedDensity

/-- The first rim is labelled 0–7, its center 8, and the extra vertex d is 9.
The six new vertices of the second rim are 10–15 and its center is 16. -/
def b (i x : ℕ) : ℕ := if x = 0 then i-1 else if x = 7 then i else 9+x

/-- The third wheel adds the six rim vertices 17–22 and the center 23. -/
def theta (i j x : ℕ) : ℕ :=
  if x = 0 then b i (j-1) else if x = 7 then b i j else 16+x

/-- List each unordered edge once. A glued rim omits its already present root edge. -/
def endpoints (i j k : ℕ) : ℕ × ℕ :=
  if k < 8 then (k, (k+1)%8)
  else if k < 16 then (8, k-8)
  else if k = 16 then (9,0)
  else if k = 17 then (9,7)
  else if k < 25 then (b i (k-18), b i (k-17))
  else if k < 33 then (16, b i (k-25))
  else if k < 40 then (theta i j (k-33), theta i j (k-32))
  else (23, theta i j (k-40))

def doubleEnds (i : ℕ) (k : Fin 33) : Fin 17 × Fin 17 :=
  let e := endpoints i 0 k
  (Fin.ofNat 17 e.1, Fin.ofNat 17 e.2)

def tripleEnds (j : ℕ) (k : Fin 48) : Fin 24 × Fin 24 :=
  let e := endpoints 1 j k
  (Fin.ofNat 24 e.1, Fin.ofNat 24 e.2)

def doubleRoots (i j : ℕ) : Finset (Fin 17) :=
  {9, 7, Fin.ofNat 17 (b i (j-1)), Fin.ofNat 17 (b i j)}

def tripleRoots (j m : ℕ) : Finset (Fin 24) :=
  {9, 7, Fin.ofNat 24 (theta 1 j (m-1)), Fin.ofNat 24 (theta 1 j m)}

def genericPair (i j : ℕ) : Bool :=
  !([(1,2), (1,7), (1,1), (2,1), (6,7)] : List (ℕ × ℕ)).contains (i,j)

def genericTriple (j m : ℕ) : Bool :=
  (j == 2 && 2 ≤ m) || (j == 7 && m ≤ 6)

private def doubleSplit : ℕ → ℕ → ℕ
  | 1, 3 => 23463959770336917656230
  | 1, 4 => 47460771045825196953105
  | 1, 5 => 51036956272259525078105
  | 1, 6 => 68918180427673347343700
  | 2, 2 => 36953941467292656223
  | 2, 3 => 180001350524909843723
  | 2, 4 => 895238395812995781223
  | 2, 5 => 4471423622253425468698
  | 2, 6 => 92200946792730718437418
  | 2, 7 => 111759662590148966093522
  | 3, 1 => 69856643486145059843397
  | 3, 2 => 36953941473409843623
  | 3, 3 => 180001350531027031123
  | 3, 4 => 895238395819112968623
  | 3, 5 => 4471423622259542655998
  | 3, 6 => 92200946792736827812098
  | 3, 7 => 111759662616852003201997
  | 4, 1 => 69856643486145216091997
  | 4, 2 => 36953941473487968123
  | 4, 3 => 180001350531105155623
  | 4, 4 => 895238395819191093123
  | 4, 5 => 4471423622259620779998
  | 4, 6 => 92200946792736866872998
  | 4, 7 => 111759662616852784447497
  | 5, 1 => 69856643486145997334997
  | 5, 2 => 36953941473878590623
  | 5, 3 => 180001350531495778123
  | 5, 4 => 895238395819581715623
  | 5, 5 => 4471423622260011399998
  | 5, 6 => 92200946792737062177498
  | 5, 7 => 111759662616862793815621
  | 6, 1 => 69856643486162109831240
  | 6, 2 => 36953941485597337498
  | 6, 3 => 180001350543214524998
  | 6, 4 => 895238395831300462498
  | 6, 5 => 4471423622272950465622
  | 6, 6 => 45635414108422852812497
  | _, _ => 0

private def tripleSplit : ℕ → ℕ → ℕ
  | 2, 2 => 1127744885167479412219239921865
  | 2, 3 => 5493205366662144558093263359365
  | 2, 4 => 27320507774135470287463380546865
  | 2, 5 => 136457019811502098838946534843740
  | 2, 6 => 2813749596346172690078875734062490
  | 2, 7 => 3410634235083156823246142579765610
  | 7, 1 => 2131855575246737360939147958281235
  | 7, 2 => 2132728667343036472782275392265611
  | 7, 3 => 2137094127708115875705859376640616
  | 7, 4 => 2158921430115589201435229493828116
  | 7, 5 => 2268057942152955830082080079765611
  | 7, 6 => 2813749597286806702598693856718735
  | _, _ => 0


private def digit {n : ℕ} (s : ℕ) (k : Fin n) : ℕ := s / 5^k.val % 5

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem double_checked :
    ∀ (i : Fin 6) (j : Fin 7), genericPair (i.val+1) (j.val+1) = true →
      admissible (doubleEnds (i.val+1)) (doubleRoots (i.val+1) (j.val+1))
        (digit (doubleSplit (i.val+1) (j.val+1))) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem triple_checked :
    ∀ (j : Fin 7) (m : Fin 7), genericTriple (j.val+1) (m.val+1) = true →
      admissible (tripleEnds (j.val+1)) (tripleRoots (j.val+1) (m.val+1))
        (digit (tripleSplit (j.val+1) (m.val+1))) := by decide +kernel

theorem double_density (i : Fin 6) (j : Fin 7) (h : genericPair (i.val+1) (j.val+1) = true)
    (W : Finset (Fin 17)) (hW : Disjoint W (doubleRoots (i.val+1) (j.val+1))) :
    4*(extraEdges (doubleEnds (i.val+1)) (doubleRoots (i.val+1) (j.val+1)) W).card ≤
      11*W.card :=
  bound_of_admissible (double_checked i j h) W hW

theorem triple_density (j m : Fin 7) (h : genericTriple (j.val+1) (m.val+1) = true)
    (W : Finset (Fin 24)) (hW : Disjoint W (tripleRoots (j.val+1) (m.val+1))) :
    4*(extraEdges (tripleEnds (j.val+1)) (tripleRoots (j.val+1) (m.val+1)) W).card ≤
      11*W.card :=
  bound_of_admissible (triple_checked j m h) W hW

/-- The critical set in Remark 5.12 attains equality. -/
theorem critical_double_wheel :
    (extraEdges (doubleEnds 2) (doubleRoots 2 7) {8,0,1,16}).card = 11 := by decide

end FractionalTriangleDecomposition.LayerDensity
