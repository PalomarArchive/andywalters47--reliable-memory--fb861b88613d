module

public import Gacs.Paper.Uniform.LiveArm
public import Gacs.Paper.Uniform.LiveParityNarrow

/-! §§9.9,11.6,19.1. One literal generates every pulse of
both physical encoding programs. Decode still takes the direct
systematic information path for the clean-column argument.
This step does not implement correction of damaged inputs or
the separate color initialization of Algorithm 19.13. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}

open Template
open scoped Classical
namespace Syntax
variable {m : ℕ} 

open Access Twelve
variable {D : Sample → Need} (u : Demand m 144 D)

abbrev preserve (u : Need) :=
  u.decode = true ∨ u.output.slot = Slot.inner false ∨ u.output.slot = Slot.inner true

abbrev header (u : Need) := u.scope.number = 0 ∨ u.scope.number = 5 ∨ u.scope.number = 6

abbrev payload (u : Need) := u.scope.number = 1 ∨ u.scope.number = 2

def broad (u : Need) : Orders :=
  if preserve u then Systematic.ribbon u
  else if header u then wideHeader u
  else if payload u then wideCall u
  else Systematic.ribbon u

def narrow (u : Need) : Orders :=
  if preserve u then (Systematic.wires u).narrow
  else if header u then narrowHeader u
  else (Systematic.wires u).narrow

def program (u : Need) : Rows := ⟨broad u,narrow u⟩

def plan (setup : ℕ) : Plan := ⟨.guarded,setup,program⟩

def keep : Test m 152 (fun t => preserve (D t)) :=
  let j := u.output.slot
  let held := Test.either (j.eq (Form.const (Slot.inner false))) (j.eq (Form.const (Slot.inner true)))
  Test.either (Flag.yes u.read).widen held

def isHeader : Test m 152 (fun t => header (D t)) :=
  let a := u.scope.eq (Form.const 0)
  let b := u.scope.eq (Form.const 5)
  let c := u.scope.eq (Form.const 6)
  Test.either a.widen (Test.either b c)

def isPayload : Test m 150 (fun t => payload (D t)) :=
  Test.either (u.scope.eq (Form.const 1)) (u.scope.eq (Form.const 2))

def broadRows : Wiring m 200 (fun t => broad (D t)) :=
  let h := Systematic.ribbonRows u
  let data := branch ((isPayload u).widen (e:=198)) (wideRows u).widen h.widen
  let body := branch ((isHeader u).widen (e:=198)) (headerRows u).widen data
  branch ((keep u).widen (e:=198)) h.widen body

def scalarRows : Wiring m 200 (fun t => narrow (D t)) :=
  let h := Systematic.information u
  let body := branch ((isHeader u).widen (e:=198)) (narrowRows u).widen h.widen
  branch ((keep u).widen (e:=198)) h.widen body

def rows (setup : ℕ) : CircuitRows (plan setup) m D :=
  ⟨(broadRows u).widen,(scalarRows u).widen⟩

def literal (setup m : ℕ) : Literal (plan setup) m :=
  let h := Calendar.issued m (plan setup)
  install _ (Protection.installArm m (plan setup) (fun d => rows d setup)) h (rows h.request.call setup)

end Syntax


end
end Gacs.Paper.Uniform.Live.Parity

