
import WUP
import Lean

/-! Check all project declarations, including private and generated constants. -/

open Lean

set_option maxRecDepth 16000
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  let mut decls := 0
  let mut thms := 0
  let mut mods := 0
  let mut failures := 0
  for i in [:env.header.moduleNames.size] do
    let nm := env.header.moduleNames[i]!
    if nm.getRoot.toString == "WUP" then
      let md := env.header.moduleData[i]!
      mods := mods + 1
      let mut count := 0
      for c in md.constants do
        count := count + 1
        if c matches .thmInfo _ then thms := thms + 1
        let axs ← collectAxioms c.name
        if (c matches .axiomInfo _) || axs.any (fun ax => !(allowed.contains ax)) then
          failures := failures + 1
          IO.println s!"UNEXPECTED {nm} {c.name} {axs}"
      IO.println s!"MODULE {nm} {count}"
      decls := decls + count
  IO.println s!"ALL_MODULES {mods} CONSTANTS {decls} THEOREMS {thms} VIOLATIONS {failures}"
  unless failures == 0 && decls > 0 do
    throwError "Project inventory did not pass the axiom check"
