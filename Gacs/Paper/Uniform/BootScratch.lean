module

public import Gacs.Paper.Uniform.BootAddress
public import Gacs.Paper.Uniform.EvalTape

/-! I → Algorithm 19.5. A countdown and a current quotient
format the evaluator's numeric startup prefix. Initialize
them in the first preparation quarter. During the second
quarter halve the number until the desired binary digit
is at the low end. Every extra hold after that is harmless. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Boot
open Nine Twelve Frontier
open scoped Classical
noncomputable section

def base (x : Sample) := 2 ^ width x
def amountBits : Num 1 base := shiftAddr
theorem positive (x : Sample) : 0 < base x := by unfold base; positivity

def early (x : Sample) := Eval.tick x < Eval.unit x.s
def rewinding : Gate 67 early := Num.lt Eval.localTime Eval.quarter.widen

/- Run-time registers under the reserved metadata. -/
variable (α : Type) [Fintype α]
def bank (x : Sample) := Table.high α (Table.data .center x)
def current (x : Sample) := bank α x % base x
def remaining (x : Sample) := bank α x / base x % base x
def atDigit (x : Sample) := (ordinal x - 1) / 2

def window : Num 28 (fun x => bank α x.blur) :=
  Num.div (Table.masked .center) (Num.lit (Table.radix α))
def present : Num 29 (fun x => current α x.blur) := Num.mod (window α) amountBits.widen
def left : Num 30 (fun x => remaining α x.blur) :=
  Num.mod (Num.div (window α) amountBits.widen) amountBits.widen

def wish : Num 65 atDigit := Num.div (Num.sub addr (Num.lit 1)) (Num.lit 2)

def now (x : Sample) :=
  if early x then stated x else
    if remaining α x = 0 then current α x else current α x / 2

def later (x : Sample) :=
  if early x then atDigit x else remaining α x - 1

theorem unchanged (x : Sample) (i j : ℕ) (h : j ≤ x.slots.utility) :
    bits x.triple.2.1 (Binary.width x.s+i) (Binary.width x.s+j) =
      bits x.blur.triple.2.1 (Binary.width x.s+i) (Binary.width x.s+j) := by
  let b := x.slots.bus x.bottom
  apply (extract b x.triple.2.1 i j h).trans
  apply Eq.trans _ (extract b x.blur.triple.2.1 i j h).symm
  apply congrArg (fun v => bits v i j)
  exact (from_load b (Binary.code x.data.center.2.1) x.data.center.2.2
      x.data.center.1 x.data.adjacent).trans
    (from_load b (Binary.code x.blur.data.center.2.1) x.blur.data.center.2.2
      x.blur.data.center.1 x.blur.data.adjacent).symm

def measured : Num 1 (fun y => stated y.blur) :=
  statedCode.rename (fun x => congrArg asNat (unchanged x (cutoff x 1) (cutoff x 0)
    (Nat.sub_le _ _)))

def placed : Num 1 (fun y => prefixed y.blur) :=
  prefixedCode.rename (fun x => congrArg asNat (unchanged x (cutoff x 2) (cutoff x 1)
    (Nat.sub_le _ _)))

def supplied : Num 1 (fun y => value y.blur) :=
  valueCode.rename (fun x => congrArg asNat (unchanged x (cutoff x 0) x.slots.utility le_rfl))

def save : Num 70 (fun x => now α x.blur) :=
  let u : Num 68 (fun y => if remaining α y.blur = 0 then current α y.blur
      else current α y.blur / 2) :=
    choose (d := 66) (p := fun y => remaining α y.blur = 0) (Num.eq (left α) (Num.lit 0)).widen
      (present α).widen (Num.div (present α) (Num.lit 2)).widen
  choose (d := 68) (p := fun y => early y.blur) (f := fun y => stated y.blur)
    rewinding.widen measured.widen u

def reduce : Num 69 (fun x => later α x.blur) :=
  choose (p := fun y => early y.blur) rewinding wish.widen (Num.sub (left α) (Num.lit 1)).widen

/-- Higher scratch values and bulk orders retain independent
literal writers. No coefficient depends on the rule being read. -/
structure Higher where
  rest : Sample → ℕ
  order : Sample → ℕ
  upper : Num 248 (fun x => rest x.blur)
  tag : Num 254 (fun x => order x.blur)

def pack (x : Sample) (u v a : ℕ) := u % base x + base x * (v % base x + base x * a)

def spare (h : Higher) : Table.Spare where
  upper x := pack x (now α x) (later α x) (h.rest x)
  stream := h.order
  write := Num.add (Num.mod (save α) amountBits.widen).widen
    (Num.mul amountBits.widen (Num.add (Num.mod (reduce α) amountBits.widen).widen
      (Num.mul amountBits.widen h.upper)))
  issue := h.tag

end
end Gacs.Paper.Uniform.Template.Boot
