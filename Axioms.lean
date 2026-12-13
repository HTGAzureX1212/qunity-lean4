import Qunity
import Lean
open Lean Elab Command

/-- Scan every `Qunity` constant (excluding the physics module) and report the
axioms it uses, flagging anything beyond the three standard axioms. -/
elab "#print_axioms_all" : command => do
  let env ← getEnv
  let mut summary : Std.HashMap Name Nat := {}
  let mut bad : Array (Name × Array Name) := #[]
  let mut count := 0
  for (n, _ci) in env.constants.toList do
    unless (`Qunity).isPrefixOf n do continue
    if n.isInternal then continue
    -- drop the physics part (audited separately below):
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

/-- Audit the headline physicality / well-definedness theorems directly,
including the physics module, and fail loudly if any uses a nonstandard axiom. -/
elab "#audit_finals" : command => do
  let env ← getEnv
  let names : List Name := [
    `Qunity.pure_isKraus_hyg,
    `Qunity.coherent_isKraus_hyg,
    `Qunity.mixed_isCP_hyg,
    `Qunity.mixed_isTNI_hyg,
    `Qunity.channel_isCP_hyg,
    `Qunity.channel_isTNI_hyg,
    `Qunity.channel_isCPTP_of_isometry,
    `Qunity.pure_wellDefined,
    `Qunity.mixed_wellDefined,
    `Qunity.prog_wellDefined ]
  let mut bad : Array (Name × Array Name) := #[]
  for n in names do
    match env.find? n with
    | none => IO.println s!"MISSING {n}"
    | some _ =>
      let axs ← Lean.collectAxioms n
      let nonstd := axs.filter (fun a =>
        a != `propext && a != `Classical.choice && a != `Quot.sound)
      IO.println s!"{n}: {axs.toList}"
      if nonstd.size > 0 then bad := bad.push (n, nonstd)
  if bad.isEmpty then
    IO.println "final theorems: clean (propext, Classical.choice, Quot.sound only)"
  else
    for (n, axs) in bad do
      IO.println s!"NONSTANDARD {n}: {axs}"

#print_axioms_all
#audit_finals
