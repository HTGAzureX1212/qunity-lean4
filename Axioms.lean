import Qunity
import Lean
open Lean Elab Command

elab "#print_axioms_all" : command => do
  let env ← getEnv
  let mut summary : Std.HashMap Name Nat := {}
  let mut bad : Array (Name × Array Name) := #[]
  let mut count := 0
  for (n, _ci) in env.constants.toList do
    unless (`Qunity).isPrefixOf n do continue
    if n.isInternal then continue
    -- drop the physics part:
    if (`Qunity.Semantics.Physics).isPrefixOf n then continue
    let axs ← Lean.collectAxioms n
    count := count + 1
    for a in axs do
      summary := summary.insert a ((summary.get? a).getD 0 + 1)
    let nonstd := axs.filter (fun a =>
      a != `propext && a != `Classical.choice && a != `Quot.sound)
    if nonstd.size > 0 then bad := bad.push (n, nonstd)
  IO.println s!"checked {count} Qunity constants (excluding Physics)"
  IO.println s!"axioms: {summary.toList}"
  if bad.isEmpty then
    IO.println "all clean (propext, Classical.choice, Quot.sound only)"
  else
    for (n, axs) in bad do
      IO.println s!"NONSTANDARD {n}: {axs}"

#print_axioms_all
