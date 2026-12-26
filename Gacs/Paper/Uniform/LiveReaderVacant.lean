module

public import Gacs.Paper.Frontier.BirthShape
public import Gacs.Paper.Uniform.LiveReaderToken

/-! §19.5. Compute both fallback prefixes from the real finite control, including the nonzero counter reloads, middle addresses, and tag distinction. No packed word is presumed in the input. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Script
open Twelve Template Parity
open scoped Classical
noncomputable section
variable {m : ℕ} {D : Sample → Need}
variable {W N Z I G H Y A J : Sample → ℕ}

open Frontier
namespace Token
variable {q : Sample → Level} (v : Desk.Scale m q)
local infixr:68 " ◇ " => cons

def headWith (s : Level) (k : Kind) : Head s :=
  {(Control.blankData s).core.val.toHead with kind := k}

def head (k : Kind) : Token m 25 (fun t => Binary.head (q t)) (fun t => headWith (q t) k) :=
  let bits : Token m 25 (fun _ => Binary.pair Binary.bit Binary.bit) (fun _ => (false,false)) :=
    (fixed Binary.bit false) ◇ (fixed Binary.bit false)
  let timer := numeric v.U.widen (fun t => Control.zeroAge (q t)) (by intro _;rfl)
  let r := (fixed (m:=m) (d:=23) Binary.kind k) ◇ middle v ◇ timer ◇ bits
  ⟨r.radix,r.value⟩

def cellWith (s : Level) (k : Kind) : Thirteen.Cell s :=
  {(Control.blankData s).core.val with kind := k}

set_option maxHeartbeats 420000 in
def cell (k : Kind) : Token m 26 (fun t => Binary.cell (q t)) (fun t => cellWith (q t) k) :=
  let bit := fixed (m:=m) (d:=24) Binary.bit false
  let pair := fixed (m:=m) (d:=24) (Binary.both Binary.bit) (fun _ => false)
  let size := numeric (v.fiveQ.add (Form.const 1)).widen (fun t => (Control.blankData (q t)).core.val.size)
    (by intro _;rfl)
  let start := numeric v.U.widen (fun t => Control.zeroAge (q t)) (by intro _;rfl)
  let stop := numeric v.last.widen (fun t => (Control.blankData (q t)).core.val.stageEnd) (by intro _;rfl)
  let r := head v k ◇ pair ◇ pair ◇ size.widen ◇ bit ◇ start.widen ◇ stop.widen ◇
    fixed (m:=m) (d:=25) Binary.pin Fourteen.blank
  ⟨r.radix,r.value⟩

def book (k : Kind) (record : Control.Local) :=
  let pair : Token m 26 (fun t => Binary.both (Binary.address (q t)))
      (fun t _ => centerAddress (q t)) :=
    let r := (middle v).cons (middle v).widen
    ⟨r.radix.widen,r.value.widen⟩
  cell v k ◇ pair ◇
    (numeric v.residence.widen (fun t => (Control.blankData (q t)).residence) (by intro _; rfl)).widen ◇
    fixed (m:=m) (d:=26) Binary.localData record

def vacancy : Token m 27 (fun t => Binary.record (q t)) (fun t => Control.blankData (q t)) :=
  ⟨(book v .vac Template.reset).radix,(book v .vac Template.reset).value⟩

def idle : Token m 27 (fun t => Binary.record (q t)) (fun t => Control.Natal.print (q t) false) :=
  ⟨(book v .latent {Template.reset with tick := true, dir := true}).radix,(book v .latent {Template.reset with tick := true, dir := true}).value⟩

def readBit {x : ∀ t, Control.D (q t)}
    (w : Token m 27 (fun t => Binary.record (q t)) x) (i : Form m 64 I) :
    Flag m 65 (fun t => Upper.readBit (Binary.code (x t)) (I t)) :=
  (w.value.widen.bitAt i).change (by
    intro t _
    change ((Nat.ofBits (Binary.code (x t))).testBit (I t)).toNat = _
    rw [Nat.testBit_ofBits]
    rfl)

end Token

end
end Gacs.Paper.Uniform.Live.Recover.Script

