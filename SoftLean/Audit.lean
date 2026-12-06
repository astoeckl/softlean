import Lean
/-!
# Axiom-Audit

`#assert_axioms thm₁ thm₂ …` schlägt fehl, wenn einer der Sätze von etwas
anderem abhängt als den drei Standardaxiomen von Lean. Damit fallen
`sorry` (`sorryAx`), `native_decide` (`Lean.ofReduceBool`, `Lean.trustCompiler`)
und selbst eingeführte Axiome beim Bauen auf.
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
      throwErrorAt id "Axiom-Audit fehlgeschlagen: {name} hängt ab von {bad}"
    logInfoAt id m!"Axiom-Audit ok: {name} {axs.toList}"

end SoftLean
