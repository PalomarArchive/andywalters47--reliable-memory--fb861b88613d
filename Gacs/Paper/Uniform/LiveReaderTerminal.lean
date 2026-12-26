module

public import Gacs.Paper.Uniform.LiveReaderPatch

/-! §§9.9, 19.5. Emit the real header correction from the upper level's own computed defaults. Validation and output share the same measured argument width. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Script
open Twelve Template Parity
open scoped Classical
noncomputable section
variable {m : ℕ} {D : Sample → Need}
variable {W N Z I G H Y A J : Sample → ℕ}

variable {Q : Sample → Level} {T : Sample → Recover.Test.Point.Addr}


def sweep (q : Desk.Scale m Q) (i : Form m 63 I) (z : Form m 148 Z)
    (d : Form m 160 (fun t => (T t).val)) :
    Wiring m 197 (fun t => Recover.Test.Point.sweep (T t) (Frontier.Binary.width (Q t))
      (Receiver.coldAt (Q t)) (Receiver.asleepAt (Q t)) (Z t) (I t)) := by
  let control := Live.Test.flag (((i.widen (e:=64)).lt q.width.widen))
  let cold := Token.readBit (Token.vacancy q) i.widen
  let asleep := Token.readBit (Token.idle q) i.widen
  let ops := fun t => Recover.Test.Point.patch (T t) (decide (I t < Frontier.Binary.width (Q t)))
    (Receiver.coldAt (Q t) (I t)) (Receiver.asleepAt (Q t) (I t))
  let row := fun k t => Recover.Test.Point.issue (ops t) k
  exact bounded z.widen row (fun k => patch d control cold asleep k) 16 (by
    intro t k e
    dsimp only [row]
    rw [Recover.Test.Point.issue,List.getElem?_eq_none (show (ops t).length ≤ k from e)])

def final (q : Desk.Scale m Q) (h : Form m 40 H)
    (i : Form m 63 I) (z : Form m 147 Z) (d : Form m 160 (fun t => (T t).val)) :
    Wiring m 199 (fun t => Recover.Test.finalize (Q t) (H t) (T t)
      (Receiver.coldAt (Q t)) (Receiver.asleepAt (Q t)) (Z t) (I t)) :=
  let cost := (Form.const 191).mul (timeTile h)
  let board := quiz q h z i.widen
  let last := sweep q i (z.sub cost.widen) d
  Wiring.choose ((z.lt cost.widen).widen (e:=197)) board last

end
end Gacs.Paper.Uniform.Live.Recover.Script

