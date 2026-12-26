module

public import Gacs.Paper.Uniform.LivePrewrite
public import Gacs.Paper.Uniform.LiveCmdRow

/-! §19.5. The actual program on a physical strip updates the
watched columns by the information pass on every pre-Process call.
Clean March time is derived from the control trajectory. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval

variable {p : Plan} {m : ℕ} {s : Level} {t : ℕ} {x i : ℤ} {v : Literal p m}
    {d : Seed s} {y : Triple s}

/-- Old information wires, including the computed terminal bits.
The control center is insensitive to masking of adjacent sites. -/
def line (v : Literal p m) (d : Seed s) (x i : ℤ) (t : ℕ) :=
  lines (current (d.site v x t i))

def Follows (v : Visit) (b : ℕ → Thread) :=
  ∀ t, v.s.compute ≤ count v.s v.addr t → t < 132*v.s.process →
    ∀ k, needed k → b (t+1) k =
      perform v (clock v.s (count v.s v.addr t)) (b t) k

private theorem noCut (z : Sample) (h : Eval.age z < z.s.process) :
    Access.cut z.blur = false := by
  rw [Access.cut,decide_eq_false_iff_not]
  intro rule
  have late := rule.1.1
  change Eval.age z = z.s.U - 1 at late
  have := stages z.s
  omega

private theorem member (z : Sample) (h : z.data.center.2.1.kind = .member) :
    (current z.blur).head.member = true := by
  change decide (z.data.center.2.1.kind = .member) = true
  exact decide_eq_true h

set_option maxHeartbeats 1100000 in
theorem fromMachine (same : p.codec = wires) (fund : Funded v (task y))
    (root : Turn.seat s.next x = 0) (a : Wave.inside s.next i) :
    Follows ⟨s.next,i,p.setup⟩ (line v d x i) := by
  intro t start finish k hk
  let w := d.trace v y root
  let u := d.site v x t i
  have age : Eval.age u = count s.next i t := w.age finish a (Wave.warm start)
  have pre : Eval.age u < u.s.process := by
    rw [age]; change count s.next i t < s.next.process
    unfold Wave.count; change t < 132*s.next.process at finish; omega
  have go : u.s.compute ≤ Eval.age u := by rw [age]; exact start
  have reach : k < Ribbon.count := by
    have g := hk.1; unfold watch at g; unfold Ribbon.count; omega
  have cl := d.initial v (show t ≤ 132*s.next.process from finish.le) (Wave.warm start)
  have l := (Seed.returned cl x i fund).narrow k reach
  have st : line v d x i (t+1) k = (current (d.site v x (t+1) i)).old.narrow k := by
    rw [line,lines,feed,ite_eq_left hk.1.stored]
  rw [st,l,Access.reply, noCut u pre,same]
  have here := member u (Seed.member cl x i)
  refine (update (adv u.blur) (p.cfg u.s) here go pre hk).trans ?_
  have whereAt : (current u.blur).head.addr = i := w.address t finish i a
  change perform ⟨s.next,(current u.blur).head.addr,p.setup⟩ (clock s.next (Eval.age u))
    (line v d x i t) k = _
  rw [whereAt,age]

end
end Gacs.Paper.Uniform.Live.Systematic
