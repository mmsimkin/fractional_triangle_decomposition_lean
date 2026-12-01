import FractionalTriangleDecomposition
import Lean.Util.CollectAxioms

/-! Audit the compiled library using the same transitive dependency query as
`#print axioms`. Select by the module that introduced each declaration so the
check also covers private theorems and results in other namespaces. -/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut names : NameSet := {}
  for modName in env.allImportedModuleNames, modData in env.header.moduleData do
    if Name.isPrefixOf `FractionalTriangleDecomposition modName then
      for info in modData.constants do
        if info.isTheorem || info.isAxiom then
          names := names.insert info.name
  unless names.contains ``FractionalTriangleDecomposition.theoremOneOne do
    throwError "The audit did not find Theorem 1.1 in the compiled library."
  for name in names.toArray.qsort Name.lt do
    let axioms ← collectAxioms name
    let unexpected := axioms.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "{name} depends on unapproved axioms {unexpected.toList}"
    if !name.isInternal then
      IO.println s!"{name}: {axioms.toList}"
  IO.println s!"Checked {names.size} theorem and axiom declarations."
