module

public import Gacs.Paper.Uniform.LiveReaderLocal

/-! §§9.9, 19.5. The validator obtains every variable field length and threshold from the existing level directory. Its offset for the local fields includes both end addresses. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Script
open Twelve Template Parity
open scoped Classical
noncomputable section
variable {m : ℕ} {D : Sample → Need}
variable {W N Z I G H Y A J : Sample → ℕ}

open Frontier

def level (u : Demand m 144 D) : Desk.Scale m (fun t => (D t).level.next) :=
  (show (fun t => t.s.next) = (fun t => (D t).level.next) from
    funext (fun t => congrArg Level.next (u.sameLevel t).symm)) ▸ Desk.first m

variable {q : Sample → Level} (v : Desk.Scale m q)
namespace Span
local infixr:68 " ◇ " => join

def address : Span m (fun t => (Binary.address (q t)).width)
    (fun t => (Recover.Test.addresses (q t)).check) := limit v.fiveQ.widen

def head : Span m (fun t => (Binary.head (q t)).width)
    (fun t => (Recover.Test.core (q t)).check) :=
  constant 8 ◇ address v ◇ limit v.U.widen ◇ bit ◇ bit

def interior : Span m (fun t => (Binary.cell (q t)).width)
    (fun t => (Recover.Test.interior (q t)).check) :=
  head v ◇ twin bit ◇ twin bit ◇ limit (v.fiveQ.add (Form.const 1)).widen ◇ bit ◇
  limit v.U.widen ◇ limit v.last.widen ◇ constant (2*Twelve.reach+1)

def fields : Span m (fun t => Binary.width (q t))
    (fun t => (Recover.Test.fields (q t)).check) :=
  interior v ◇ twin (address v) ◇ limit v.residence.widen ◇ localFields

end Span

end
end Gacs.Paper.Uniform.Live.Recover.Script

