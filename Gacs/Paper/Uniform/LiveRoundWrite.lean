module

public import Gacs.Paper.Uniform.LiveRoundTerms

@[expose] public section

namespace Gacs.Paper.Uniform.Live.RoundCast
open Nine Twelve Template Access
open scoped Classical Template.Eval
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 2000

variable (m : ℕ)

def seam : Form m 65 (fun x => place x.s.Q (now x) (Access.current x).head.addr) :=
  let q : Form m 1 (fun x => x.s.Q) := Form.use sizeQ
  let w := ((Form.const 3).mul (unit m)).add (((Form.const 4).mul q).widen)
  (w.widen (e:=64)).add ((Form.const 2).mul (ordinal m))

def stop : Form m 5 (fun x => done x.s.Q (now x)) :=
  let q : Form m 1 (fun x => x.s.Q) := Form.use sizeQ
  ((Form.const 3).mul (unit m)).add (((Form.const 14).mul q).widen)

def suffix (r : Fin 3) : Form m 70 (fun x =>
    (Access.current x).bit.toNat + 2*(bank r (side true x).old.votes % 2^(Store.wide x.s-1))) :=
  Form.add (Access.output m).widen
    ((Form.const 2).mul ((other m true r).mod (Access.half m).widen))

def echo (r : Fin 3) : Form m 71 (fun x =>
    if (Access.current x).head.addr == (beginAt x:ℤ) then bank r (Access.current x).old.votes
    else bank r (side (decide ((Access.current x).head.addr < (beginAt x:ℤ))) x).old.votes) :=
  let a := Form.choose (p := fun x => (Access.current x).head.addr < (beginAt x:ℤ))
    (Access.before m).widen (other m true r) (other m false r)
  (Form.choose (p := fun x => (Access.current x).head.addr == (beginAt x:ℤ))
    (point m).widen (prior m r).widen a).change (by
      intro x _
      by_cases k : (Access.current x).head.addr < (beginAt x:ℤ) <;> simp [k])

def castTerm (r : Fin 3) :
    Form m 79 (fun x => cast x.s (utility x.s.next) (screen x) r) := by
  let member : Test m 67 (fun x => (beginAt x:ℤ) ≤ (Access.current x).head.addr ∧
      (Access.current x).head.addr < (beginAt x + Store.wide x.s:ℕ)) :=
    (Flag.yes (window m)).adjust (by intro x _; simp)
  let put := Form.choose member.widen (suffix m r) (prior m r).widen
  let emit := Form.choose ((tick m).lt (stop m).widen).widen (echo m r) (prior m r).widen
  let body := Form.choose (((tick m).widen.lt (seam m)).widen) put.widen emit
  exact (Form.choose (Flag.yes (capture m r)).widen body (prior m r).widen).widen

def writeTerm : Form m 81 (fun x => write x.s (utility x.s.next) (screen x)) :=
  Form.choose (Flag.yes (closing m)).widen (voteTerm m).widen (castTerm m 2)

/-- The new literal outputs fit inside 104 levels, hence also inside
the existing 246-level writer. No new instruction or register is used. -/
theorem literal : LiteralGoal :=
  fun m => ⟨fun r => ⟨(castTerm m r).widen⟩,⟨(writeTerm m).widen⟩⟩
#print axioms literal

end
end Gacs.Paper.Uniform.Live.RoundCast

