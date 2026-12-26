module

public import Gacs.Paper.Uniform.LiveOffsets

/-! I → F. The current operand location and local gate
are computed from the same arithmetic descriptor. Every
scheduled drawer writes an explicit gate into the result
window, including identity as a real old-source copy. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Instruction
open Template
open scoped Classical
noncomputable section

structure Board (m d : ℕ) (l : Sample → ℕ) (v : Sample → Circuit) where
  source : Duo m d (fun t => (v t).args (l t))
  apply : Operation m d (fun t => (v t).gate)
  real : ∀ t, (v t).gate.opcode ≠ 0

namespace Board
variable {m d e : ℕ} {u v : Sample → Circuit} {a b c : Sample → ℕ}
  {l : Sample → ℕ} {k : Sample → Bool}

def widen (x : Board m d l u) (h : d ≤ e := by decide) : Board m e l u :=
  ⟨x.source.widen h,x.apply.widen h,x.real⟩

def choose {p : Sample → Prop} [DecidablePred p] (q : Test m d p)
    (x : Board m d l u) (y : Board m d l v) :
    Board m (d+2) l (fun t => if p t then u t else v t) :=
  ⟨(Duo.choose q x.source y.source).rename (by intro t _; by_cases h : p t <;> simp [h]),
    (Operation.choose q x.apply y.apply).rename (by intro t _; by_cases h : p t <;> simp [h]),
    by intro t; split; exact x.real t; exact y.real t⟩

def fill (b : Bool) : Board m (d+1) l (fun _ => noneAt b) :=
  ⟨Duo.none,Operation.fixed (.fill b),by intro t; cases b <;> decide⟩

def one (port : Form m 75 l) (s : Form m 98 a) (p : Form m 98 b) :
    Board m 100 l (fun t => single (a t,b t)) :=
  ⟨Duo.choose (Flag.yes (port.same (Form.const 0))).widen (Duo.pair s p) Duo.none,
    Operation.fixed (.copy (none,loadSlot 0)),fun _ => by simp [single,Act.opcode]⟩

variable {q r z : Sample → Pair}

def unary (port : Form m 75 l) (s : Duo m 98 q) :
    Board m 100 l (fun t => single ((q t).getD (0,0))) :=
  one port s.piece s.slot

def binary (port : Form m 75 l) (x : Duo m 98 q) (y : Duo m 98 r) (logic : Flag m 98 k) :
    Board m 102 l (fun t => double ((q t).getD (0,0)) ((r t).getD (0,0)) (k t)) :=
  let a := Duo.pair x.piece x.slot
  let b := Duo.pair y.piece y.slot
  let right := Duo.choose (Flag.yes (port.same (Form.const 1))).widen b Duo.none
  let op := Operation.choose (Flag.yes logic)
    (Operation.fixed (.xor (none,loadSlot 0) (none,loadSlot 1)))
    (Operation.fixed (.and (none,loadSlot 0) (none,loadSlot 1)))
  ⟨Duo.choose (Flag.yes (port.same (Form.const 0))).widen a.widen right,op.widen,
    by intro t; cases k t <;> simp [double,Act.opcode]⟩

def ternary (port : Form m 75 l) (x : Duo m 98 q) (y : Duo m 98 r) (w : Duo m 98 z) :
    Board m 102 l (fun t => allAt ((q t).getD (0,0)) ((r t).getD (0,0)) ((z t).getD (0,0))) :=
  let a := Duo.pair x.piece x.slot
  let b := Duo.pair y.piece y.slot
  let c := Duo.pair w.piece w.slot
  let right := Duo.choose (Flag.yes (port.same (Form.const 1))).widen b c
  let term := Duo.choose (Flag.yes (port.same (Form.const 0))).widen a.widen right
  ⟨term.rename (by
    intro t _
    simp only [allAt]
    split_ifs <;> rfl),Operation.fixed (.vote (none,loadSlot 0) (none,loadSlot 1)
      (none,loadSlot 2)),fun _ => by simp [allAt,Act.opcode]⟩

end Board
end
end Gacs.Paper.Uniform.Live.Instruction
