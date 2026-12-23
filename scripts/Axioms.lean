import Econometrics
import EconometricsExamples
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  for mod in env.header.moduleNames do
    if mod.getRoot == `Econometrics || mod.getRoot == `EconometricsExamples then
      let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
      let names := env.header.moduleData[idx.toNat]!.constNames
      for n in names do
        if (env.find? n).isSome then
          let axs ← collectAxioms n
          IO.println s!"{mod}\t{n}\t{String.intercalate "," (axs.toList.map toString).mergeSort}"

