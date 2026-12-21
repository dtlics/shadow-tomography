import LeanChecker

/-! Replay the named module in a new environment built from its imports. -/

open Lean

#eval show IO Unit from do
  let some target ← IO.getEnv "WUP_REPLAY_TARGET"
    | throw <| IO.userError "Set WUP_REPLAY_TARGET to one WUP module."
  let m := target.toName
  unless m.getRoot.toString == "WUP" do
    throw <| IO.userError "Bad project module"
  IO.println s!"REPLAY {m}"
  replayFromImports m
  IO.println s!"CHECKED {m}"
