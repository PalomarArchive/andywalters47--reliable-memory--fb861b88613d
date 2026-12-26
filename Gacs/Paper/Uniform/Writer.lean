module

public import Gacs.Paper.Uniform.Step
public import Gacs.Paper.Uniform.Rows
public import Gacs.Paper.Uniform.Latch

/-! I → Upper.invisible. An optional §19 writer must itself be
one literal expression per field, evaluated on the actual bus.
Its meaning on a raw triple is its proposed value on the visible
ports. This permits replacing the four decision bits and issuing
packet commands without hiding a rule inside a projection. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Frontier
open Strong (Word)
open scoped Classical Control
noncomputable section

def Sample.blur (x : Sample) : Sample :=
  ⟨x.bottom,x.slots,Upper.sensed x.bottom x.slots x.data⟩

theorem blur_twice (x : Sample) : x.blur.blur = x.blur := by
  simp only [Sample.blur,Upper.sensed,Twenty.ports_twice]

theorem next_blur (x : Sample) : next x.blur = next x := by
  unfold next
  rw [Control.step_eq,Control.step_eq]
  simp only [Sample.old,Sample.blur,Upper.sensed,Upper.ports,Twenty.ports_twice]

set_option genInjectivity false in
structure Writer where
  vote : Sample → Control.Decision
  mail : Sample → ℕ
  order : Sample → ℕ
  voteCode : Block 180 (fun _ => Binary.result) (fun x => vote x.blur)
  mailCode : Num 254 (fun x => mail x.blur)
  orderCode : Num 254 (fun x => order x.blur)

namespace Writer
variable (v : Writer)

def updated (x : Sample) := Control.put (next x) (v.vote x.blur)

-- §14.2. On disappearance or creation there is no old computer
-- to execute. Both branches clear the strip and the utility.
def resetAt (x : Sample) := (next x).kind = .vac ∨ x.data.center.2.1.kind = .vac
def resetGate : Gate 254 resetAt := Gate.or nextVacant.widen (atKind none .vac).widen

def utility (x : Sample) := if resetAt x then 0 else v.mail x.blur
def tags (x : Sample) := if resetAt x then 1 else v.order x.blur

def rows (r : Calls) : Rows where
  data x := numberOf (Binary.record x.s) (v.updated x)
  aux := v.utility
  order := v.tags
  d := (step r (fun x => v.vote x.blur) v.voteCode).widen
  u := choose resetGate (Num.lit 0) v.mailCode
  t := choose resetGate (Num.lit 1) v.orderCode

end Writer
end
end Gacs.Paper.Uniform.Template
