import AdaptiveFTRL
import Lean.Util.CollectAxioms

/-! Check the dependencies of every declaration in the project, including private lemmas. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut total := 0
  let mut proofs := 0
  let mut files := 0
  for h : i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]
    unless (`AdaptiveFTRL).isPrefixOf mod do continue
    files := files + 1
    for decl in env.header.moduleData[i]!.constNames do
      let some info := env.find? decl | throwError "Declaration {decl} is missing"
      if info.isTheorem then proofs := proofs + 1
      if info.isTheorem || info.isDefinition || info matches .axiomInfo _ then
        total := total + 1
        for ax in ← collectAxioms decl do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "Unexpected axiom {ax} in {decl}"
  if proofs == 0 then throwError "No theorems found"
  logInfo m!"Checked {total} declarations ({proofs} theorems) across {files} modules."
