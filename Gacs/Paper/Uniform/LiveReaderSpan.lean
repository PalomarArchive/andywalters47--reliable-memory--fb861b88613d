module

public import Gacs.Paper.Uniform.LiveReaderChart

/-! §19.5. Compose variable-size fields as comparisons on an explicitly charged offset. A fixed validation program follows the same order as the packet parser. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Script
open Twelve Template Parity
open scoped Classical
noncomputable section
variable {m : ℕ} {D : Sample → Need}
variable {W N Z I G H Y A J : Sample → ℕ}

open Recover.Test

structure Span (m : ℕ) (n : Sample → ℕ) (v : Sample → ℕ → Gate) where
  step : ∀ {i}, Form m 60 i → Form m 60 (fun t => i t + n t)
  test : ∀ {i}, Form m 60 i → Chart m (fun t => v t (i t))

namespace Span
variable {a b : Sample → ℕ → Gate}
def bit : Span m (fun _ => 1) (fun _ _ => Gate.top) where
  step i := ((Form.const 1).append i).change (by intro _ _;exact Nat.add_comm _ _)
  test _ := Chart.top

def limit (n : Form m 40 N) :
    Span m (fun t => Nat.clog 2 (N t)) (fun t => (Recover.Test.bound (N t)).check) where
  step i := ((n.clog.widen (e:=59)).append i).change (by intro _ _;exact Nat.add_comm _ _)
  test i := Chart.limit i n.clog.widen n.widen

def constant (n : ℕ) : Span m (fun _ => Nat.clog 2 n) (fun _ => (Recover.Test.bound n).check) :=
  limit (Form.const n)

def depth : Span m (fun _ => Nat.clog 2 (Twelve.healSpan+1)) (fun _ => exactDepth.check) where
  step := (constant (Twelve.healSpan+1)).step
  test i := Chart.pair false ((constant (Twelve.healSpan+1)).test i)
    (Chart.flip (Chart.limit i (Form.const (Nat.clog 2 (healSpan+1))) (Form.const 1)))

def join (p : Span m N a) (q : Span m W b) :
    Span m (fun t => N t + W t)
      (fun t i => Gate.both (a t i) (b t (i + N t))) where
  step i := (q.step (p.step i)).change (by intro _ _;exact Nat.add_assoc _ _ _)
  test i := Chart.pair false (p.test i) (q.test (p.step i))

def twin (p : Span m N a) :
    Span m (fun t => N t + N t)
      (fun t i => Gate.both (a t i) (a t (i + N t))) := join p p

end Span

end
end Gacs.Paper.Uniform.Live.Recover.Script

