module

public import Gacs.Paper.Uniform.LiveReaderDispatch
public import Gacs.Paper.Frontier.BirthShape

/-! §19.13. Produce either latent control word from the upper level
directory. Encode the issuer color, tick and direction, with an empty result.
These are literal operand terms, including the full reload timers. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Script
open Twelve Template Parity
open scoped Classical
noncomputable section
variable {m : ℕ} {D : Sample → Need}
variable {W N Z I G H Y A J : Sample → ℕ}

open Frontier
namespace LiftOperand
open Script.Token (cons fixed numeric middle)
variable (b : Bool)
variable {q : Sample → Level} (v : Desk.Scale m q)
local infixr:68 " ◇ " => cons

def headWith (s : Level) (k : Kind) : Head s :=
  {(Control.blankData s).core.val.toHead with kind := k, color := b}

def head (k : Kind) : Token m 25 (fun t => Binary.head (q t)) (fun t => headWith b (q t) k) :=
  let bits : Token m 25 (fun _ => Binary.pair Binary.bit Binary.bit) (fun _ => (b,false)) :=
    (fixed Binary.bit b) ◇ (fixed Binary.bit false)
  let timer := numeric v.U.widen (fun t => Control.zeroAge (q t)) (by intro _;rfl)
  let r := (fixed (m:=m) (d:=23) Binary.kind k) ◇ middle v ◇ timer ◇ bits
  ⟨r.radix,r.value⟩

def cellWith (s : Level) (k : Kind) : Thirteen.Cell s :=
  {(Control.blankData s).core.val with kind := k, color := b}

set_option maxHeartbeats 420000 in
def cell (k : Kind) : Token m 26 (fun t => Binary.cell (q t)) (fun t => cellWith b (q t) k) :=
  let bit := fixed (m:=m) (d:=24) Binary.bit false
  let pair := fixed (m:=m) (d:=24) (Binary.both Binary.bit) (fun _ => false)
  let size := numeric (v.fiveQ.add (Form.const 1)).widen (fun t => (Control.blankData (q t)).core.val.size)
    (by intro _;rfl)
  let start := numeric v.U.widen (fun t => Control.zeroAge (q t)) (by intro _;rfl)
  let stop := numeric v.last.widen (fun t => (Control.blankData (q t)).core.val.stageEnd) (by intro _;rfl)
  let r := head b v k ◇ pair ◇ pair ◇ size.widen ◇ bit ◇ start.widen ◇ stop.widen ◇
    fixed (m:=m) (d:=25) Binary.pin Fourteen.blank
  ⟨r.radix,r.value⟩

def book (k : Kind) :=
  let pair : Token m 26 (fun t => Binary.both (Binary.address (q t)))
      (fun t _ => centerAddress (q t)) :=
    let r := (middle v).cons (middle v).widen
    ⟨r.radix.widen,r.value.widen⟩
  cell b v k ◇ pair ◇
    (numeric v.residence.widen (fun t => (Control.blankData (q t)).residence) (by intro _; rfl)).widen ◇
    fixed (m:=m) (d:=26) Binary.localData {Template.reset with tick := true, dir := true}

def idle : Token m 27 (fun t => Binary.record (q t)) (fun t => Control.Natal.print (q t) b) :=
  ⟨(book b v .latent).radix,(book b v .latent).value⟩

end LiftOperand
end
end Gacs.Paper.Uniform.Live.Recover.Script
