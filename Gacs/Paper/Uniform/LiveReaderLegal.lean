module

public import Gacs.Paper.Uniform.LiveReaderLevels

/-! §19.5. Emit every comparison for the member, growth, channel, and exceptional addresses. The vacant and final Rand comparisons follow the record tests in the same instruction list. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Script
open Twelve Template Parity
open scoped Classical
noncomputable section
variable {m : ℕ} {D : Sample → Need}
variable {W N Z I G H Y A J : Sample → ℕ}

variable {q : Sample → Level} (v : Desk.Scale m q)

namespace Chart
def tag (k : ℕ) : Chart m (fun _ => Recover.Test.tag k) :=
  limit (Form.const 0) (Form.const 3) (Form.const k)

def range (k : ℕ) (l : Form m 40 A) (h : Form m 40 N) :
    Chart m (fun t => Recover.Test.range (q t) k (A t) (N t)) :=
  let address := v.fiveQ.clog.widen (e:=60)
  let low := limit (Form.const 3) address l.widen
  let high := limit (Form.const 3) address h.widen
  pair false (pair false (flip (tag k)) (tag (k+1))) (pair false (flip low) high)

def allowed : Chart m (fun t => Recover.Test.allowed (q t)) :=
  let a := v.q
  let b := (Form.const 2).mul a
  let c := (Form.const 3).mul a
  let d := (Form.const 4).mul a
  pair true (tag 3)
    (pair true (range v 3 (a.add (Form.const 1)).widen b.widen)
    (pair true (range v 4 c.widen (d.sub (Form.const 1)).widen)
    (pair true (range v 5 a.widen b.widen)
    (pair true (range v 6 c.widen d.widen)
      (range v 7 b.widen c.widen)))))

def valid : Chart m (fun t => Recover.Test.valid (q t)) :=
  pair false ((Span.fields v).test (Form.const 0)) (allowed v)

def review (h : Form m 40 H) :
    Deck m (fun t => Recover.Test.quiz (q t) (H t)) :=
  let rand := limit ((h.sub (Form.const 1)).widen (e:=60)) (Form.const 1) (Form.const 1)
  (((valid v) 112).append (tag 1 113)).append (rand 114)
end Chart

end
end Gacs.Paper.Uniform.Live.Recover.Script

