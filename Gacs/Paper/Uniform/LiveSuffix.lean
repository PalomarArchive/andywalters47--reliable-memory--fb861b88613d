module

public import Gacs.Paper.Uniform.LiveTransfer

/-! I → 19.5. Write the requested directory bit, a held
argument bit, interior star or right wall. The feeder for
Interpr and My-rules retains priority on the left. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk
open Nine Template Table
open scoped Classical Template.Eval
noncomputable section

def symbol (f : ℕ) (p : Sample → Pins) (t : Sample) : Option Gacs.Paper.Letter :=
  let k := Boot.ordinal t
  if k < wall f t then
    if k < limit f t then
      if k < arguments f t then
        some (binaryLetter (ink (Process.directory (names f t.s)) (start t) k))
      else some (binaryLetter (p t).held)
    else some .star
  else none

namespace PinForm
variable {m : ℕ} (f : ℕ) {p : Sample → Pins} (a : PinForm m p)

def script : Form m 188 (fun t => idx (symbol f p t)) :=
  let i := statement m
  let before := i.lt (startOfData m f).widen
  let live := i.lt (endOfData m f).widen
  let inside := i.lt (endOfSpace m f).widen
  let use := Form.choose before.widen (writeDigit (engraved m f)) (writeDigit a.held).widen
  let star := Form.const (m := m) (d := 103) (idx (some (Gacs.Paper.Letter.star)))
  let padded := Form.choose live.widen use star
  (Form.choose inside.widen padded (Form.const (idx (none : Option Gacs.Paper.Letter)))).widen.change
    (by
      intro t _
      dsimp only [symbol]
      split_ifs <;> rfl)

def suffix : Boot.Suffix :=
  let b := paint (f := symbol f p) (a.script f)
  ⟨b.value,b.code⟩

theorem spelled (t : Sample) (h : Shape m t) :
    (a.suffix f).symbol t = symbol f p t := (paint (f := symbol f p) (a.script f)).correct t h

def writer : Eval.Adjunct (Bool × Bool) :=
  ⟨(a.next f).value,(a.next f).code.widen⟩

theorem step (t : Sample) (h : Shape m t) :
    (a.writer f).extra t = (plan f t).move (Boot.ordinal t) (elapsed t) (p t) :=
  (a.next f).correct t h

end PinForm
end
end Gacs.Paper.Uniform.Live.Desk
