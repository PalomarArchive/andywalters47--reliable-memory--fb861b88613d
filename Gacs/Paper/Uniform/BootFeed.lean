module

public import Gacs.Paper.Uniform.BootRegister
public import Gacs.Paper.Uniform.BootSpelling

/-! I → 19.5. Initialize uses the actual serial header
and self-query outputs at the recorded physical addresses.
Only the string following My-rules (parameter directory,
input arguments, trailing padding and right wall) remains
the responsibility of a separate literal expression. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Boot
open Nine Twelve Frontier Table
open scoped Classical Eval
noncomputable section

structure Suffix where
  symbol : Sample → Option Letter
  code : Wire 190 (fun x => symbol x.blur)

def zero : Gate 67 (fun x => ordinal x = 0) := Num.eq addr (Num.lit 0)
def first : Gate 66 (fun x => ordinal x.blur ≤ prefixed x.blur) := Num.le addr placed.widen
def second : Gate 66 (fun x => ordinal x.blur ≤ prefixed x.blur + stated x.blur) :=
  Num.le addr (Num.add placed measured).widen
def answerBit : Bit 5 (fun x => decide (value x.blur = 1)) :=
  Bit.ofGate (Num.eq supplied (Num.lit 1))

variable (α : Type) [Fintype α]

def odd : Gate 69 (fun x => (ordinal x - 1) % 2 = 0) :=
  (Num.eq (Num.mod (Num.sub addr (Num.lit 1)) (Num.lit 2)) (Num.lit 0))

def firstBit : Bit 74 (fun x => digit (ordinal x.blur) (prefixed x.blur) (current α x.blur)) :=
  let u : Bit 34 (fun x => decide (current α x.blur % 2 = 1)) :=
    Bit.ofGate (Num.eq (Num.mod (present α) (Num.lit 2)) (Num.lit 1))
  Bit.ite (p := fun x => ordinal x.blur = prefixed x.blur)
    (Num.eq addr placed.widen).widen (Bit.pure false)
    (Bit.ite (p := fun x => (ordinal x.blur-1)%2 = 0) odd.widen (Bit.pure true) u.widen)

def emit {d : ℕ} {v : Sample → Bool} (e : Bit (d+1) v) :
    Wire (d+3) (fun x => some (binaryLetter (v x))) :=
  (choose e.yes (Num.lit (idx (some (binaryLetter true))))
    (Num.lit (idx (some (binaryLetter false))))).rename (by intro x; cases h : v x <;> simp [h])

variable (c : Suffix)
def letter (x : Sample) : Option Letter :=
  if ordinal x = 0 then none
  else if ordinal x ≤ prefixed x then
    some (binaryLetter (digit (ordinal x) (prefixed x) (current α x)))
  else if ordinal x ≤ prefixed x + stated x then some (binaryLetter (decide (value x = 1)))
  else c.symbol x

def feed : Eval.Feeder where
  symbol := letter α c
  read := Eval.branch (p := fun y => ordinal y.blur = 0) zero.widen
    (Num.lit (idx (none : Option Letter)))
    (Eval.branch (p := fun y => ordinal y.blur ≤ prefixed y.blur) first.widen (emit (firstBit α)).widen
      (Eval.branch (p := fun y => ordinal y.blur ≤ prefixed y.blur + stated y.blur)
        second.widen (emit answerBit).widen c.code.widen))

end
end Gacs.Paper.Uniform.Template.Boot
