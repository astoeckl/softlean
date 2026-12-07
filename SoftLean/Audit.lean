import Lean
/-!
# Axiom audit

`#assert_axioms thm₁ thm₂ …` fails if one of the theorems depends on anything
other than Lean's three standard axioms. This makes `sorry` (`sorryAx`),
`native_decide` (`Lean.ofReduceBool`, `Lean.trustCompiler`) and self-declared
axioms show up at build time.
-/
open Lean Elab Command

namespace SoftLean

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#assert_axioms " ids:ident+ : command => do
  for id in ids do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let axs ← liftCoreM <| collectAxioms name
    let bad := axs.toList.filter (fun a => !allowedAxioms.contains a)
    unless bad.isEmpty do
      throwErrorAt id "axiom audit failed: {name} depends on {bad}"
    logInfoAt id m!"axiom audit ok: {name} {axs.toList}"

end SoftLean
