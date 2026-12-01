import FractionalTriangleDecomposition.PathEmbeddings
import FractionalTriangleDecomposition.PatternGraph

/-! # The paper's labels for one, two, and three glued wheels -/

namespace FractionalTriangleDecomposition.Pinwheel
open Finset

namespace WheelLabels

def baseOld : Fin 3 ↪ Fin 10 := ⟨![7,0,9], by decide⟩
def wheelA : Fin 9 ↪ Fin 10 := Fin.castSuccEmb
def first : WheelGluing (Fin 3) (Fin 10) where
  old := baseOld
  wheel := wheelA
  tail := 0
  head := 1
  joinTail := rfl
  joinHead := rfl
  overlap := by decide
  cover := by decide

def bLabel (i : Fin 7) (x : Fin 9) : Fin 17 :=
  if x = 8 then 16 else Fin.ofNat 17 (LayerDensity.b (i.val+1) x.val)

private theorem b_inj : ∀ i : Fin 7, Function.Injective (bLabel i) := by
  change ∀ i, ∀ ⦃x y : Fin 9⦄, bLabel i x = bLabel i y → x = y
  decide

def wheelB (i : Fin 7) : Fin 9 ↪ Fin 17 := ⟨bLabel i,b_inj i⟩

private theorem le₁₀ : 10 ≤ 17 := by decide

def second (i : Fin 7) : WheelGluing (Fin 10) (Fin 17) where
  old := Fin.castLEEmb le₁₀
  wheel := wheelB i
  tail := wheelA (i.castSucc+1).castSucc
  head := wheelA i.castSucc.castSucc
  joinTail := (by decide : ∀ l : Fin 7,
    Fin.castLE le₁₀ (wheelA (l.castSucc+1).castSucc) = wheelB l 7) i
  joinHead := (by decide : ∀ l : Fin 7,
    Fin.castLE le₁₀ (wheelA l.castSucc.castSucc) = wheelB l 0) i
  overlap := (by decide : ∀ l : Fin 7, ∀ x : Fin 10, ∀ j : Fin 9,
    Fin.castLE le₁₀ x = wheelB l j → j=7 ∨ j=0) i
  cover := (by decide : ∀ l : Fin 7, ∀ y : Fin 17,
    (∃ x : Fin 10, Fin.castLE le₁₀ x = y) ∨ ∃ j, wheelB l j = y) i

def cLabel (j : Fin 7) (x : Fin 9) : Fin 24 :=
  if x = 8 then 23 else Fin.ofNat 24 (LayerDensity.theta 1 (j.val+1) x.val)

private theorem c_inj : ∀ j : Fin 7, Function.Injective (cLabel j) := by
  change ∀ j, ∀ ⦃x y : Fin 9⦄, cLabel j x = cLabel j y → x = y
  decide

def wheelC (j : Fin 7) : Fin 9 ↪ Fin 24 := ⟨cLabel j,c_inj j⟩

private theorem le₁₇ : 17 ≤ 24 := by decide

def third (j : Fin 7) : WheelGluing (Fin 17) (Fin 24) where
  old := Fin.castLEEmb le₁₇
  wheel := wheelC j
  tail := wheelB 0 (j.castSucc+1).castSucc
  head := wheelB 0 j.castSucc.castSucc
  joinTail := (by decide : ∀ l : Fin 7,
    Fin.castLE le₁₇ (wheelB 0 (l.castSucc+1).castSucc) = wheelC l 7) j
  joinHead := (by decide : ∀ l : Fin 7,
    Fin.castLE le₁₇ (wheelB 0 l.castSucc.castSucc) = wheelC l 0) j
  overlap := (by decide : ∀ l : Fin 7, ∀ x : Fin 17, ∀ v : Fin 9,
    Fin.castLE le₁₇ x = wheelC l v → v=7 ∨ v=0) j
  cover := (by decide : ∀ l : Fin 7, ∀ y : Fin 24,
    (∃ x : Fin 17, Fin.castLE le₁₇ x = y) ∨ ∃ v, wheelC l v = y) j

def wheelEdges : Finset (Sym2 (Fin 9)) :=
  (Finset.univ.image (fun i : Fin 8 => s((8:Fin 9),i.castSucc))) ∪
    (Finset.univ.image (fun i : Fin 8 => s(i.castSucc,(i+1).castSucc)))

def baseEdges : Finset (Sym2 (Fin 3)) := {s(0,1),s(2,1),s(0,2)}

def edgeUnion {U W : Type*} [DecidableEq W] (g : WheelGluing U W) (old : Finset (Sym2 U)) :=
  old.map g.old.sym2Map ∪ wheelEdges.map g.wheel.sym2Map

def firstEdges := edgeUnion first baseEdges
def doubleEdges (i : Fin 7) := edgeUnion (second i) firstEdges
def tripleEdges (j : Fin 7) := edgeUnion (third j) (doubleEdges 0)

set_option maxRecDepth 10000 in
theorem double_eq_labels : ∀ i : Fin 7, doubleEdges i =
    univ.image (RootedDensity.edgeLabel (LayerDensity.doubleEnds (i.val+1))) := by decide +kernel

set_option maxRecDepth 10000 in
theorem triple_eq_labels : ∀ j : Fin 7, tripleEdges j =
    univ.image (RootedDensity.edgeLabel (LayerDensity.tripleEnds (j.val+1))) := by decide +kernel

end WheelLabels
end FractionalTriangleDecomposition.Pinwheel
