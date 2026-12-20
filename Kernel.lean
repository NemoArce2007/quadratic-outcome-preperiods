import Lean.Replay
import Lean.Util.CollectAxioms
open Lean

/-- Read only data from the seven checked modules. Replay against a second
    environment containing Std, and test all resulting theorem dependencies. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let raw ← importModules #[{module := `Mean}] {} 0
  let mut base ← importModules #[{module := `Std}] {} 0
  let mut count := 0
  let mut thms := 0
  let mut aux := 0
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let targets := #[`Delay.game_rule,`Delay.result,`Delay.unbounded,
                  `Bridge.minima_iff,`Bridge.paper,`Bridge.unbounded,`Bridge.beats_affine,
                  `Delay.Table.classification,`Delay.Table.paperTable,`Delay.Table.corollary4]
  for mod in #[`Core, `Rows, `Main, `Bridge, `Windows, `Classes, `Mean] do
    let some i := raw.getModuleIdx? mod | throw <| IO.userError s!"Missing {mod}"
    let block := raw.header.moduleData[i]!.constants
    let mut additions : Std.HashMap Name ConstantInfo := {}
    let mut results : Array Name := #[]
    for ci in block do
      if ci matches .axiomInfo _ then throw <| IO.userError s!"New axiom: {ci.name}"
      if ci.isUnsafe || ci.isPartial then
        unless ["._cstage1", "._cstage2", "._unsafe_rec"].any (fun tail => ci.name.toString.endsWith tail) do
          throw <| IO.userError s!"Unexpected unsafe/partial declaration {ci.name}"
        aux := aux + 1
        continue
      if ci matches .thmInfo _ then results := results.push ci.name
      additions := additions.insert ci.name ci
    base ← base.replay additions
    for n in results do
      unless (base.find? n).isSome do throw <| IO.userError s!"Missing replayed theorem: {n}"
      let (_,deps) := ((CollectAxioms.collect n).run base).run {}
      for x in deps.axioms do
        unless allowed.contains x do throw <| IO.userError s!"{n}: unexpected axiom {x}"
      if targets.contains n then IO.println s!"  {n} {deps.axioms}"
    IO.println s!"{mod} replayed {additions.size} constants including {results.size} theorem declarations"
    count := count + additions.size
    thms := thms + results.size
  for n in targets do
    unless (base.find? n).isSome do throw <| IO.userError s!"Target not replayed: {n}"
  IO.println s!"PASS. Replayed {count} constants, {thms} theorems, {aux} unsafe/partial skipped."
