module

public import Gacs.Paper.Uniform.LiveParityCalls

/-! §19.1. Literal arithmetic for the four-tick scan. The
choice of a local operation inspects only the tick and address.
Neighbor data are operands of the emitted hardware instruction. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}

open Template
open scoped Classical
namespace Syntax
variable {m : ℕ} 

variable {N I Z G A : Sample → ℕ} {F : Sample → Choice}

def spanRow (a : Form m 40 N) : Form m 42 (fun t => span (N t)) :=
  (Form.const 1).add ((Form.const 4).mul a)

def scanRow (a : Form m 40 N) : Form m 43 (fun t => scans (N t)) :=
  (spanRow a).add (spanRow a)

def pullRow (n : Form m 40 N) (i : Form m 64 I) (dir : Bool) :
    Operation m 72 (fun t => pull (N t) dir (I t)) := by
  cases dir
  · exact Operation.choose (((Form.const 0).lt i).widen)
      (Operation.fixed (.copy (some false,carrier))) (Operation.fixed (.fill false))
  exact Operation.choose (((i.add (Form.const 1)).lt n.widen).widen)
    (Operation.fixed (.copy (some true,carrier))) (Operation.fixed (.fill false))

def takeRow (a : Form m 165 A) (i : Form m 64 I) (z : Form m 165 Z) (dir : Bool) :
    Operation m 174 (fun t =>
      tap (if (if dir then I t+Z t=A t else A t+Z t=I t ∧ 0 < Z t)
        then .take else .ignore)) := by
  let yes := Operation.fixed (m:=m) (d:=171) (tap .take)
  let no := Operation.fixed (m:=m) (d:=171) (tap .ignore)
  cases dir
  · let both := Test.both ((a.add z).eq i.widen) (((Form.const 0).lt z).widen)
    exact (Operation.choose both.widen yes no).rename (by
      intro t _; simp only [Bool.false_eq_true,ite_false]; split <;> rfl)
  exact (Operation.choose (((i.widen.add z).eq a.widen).widen) yes no).rename (by
    intro t _; simp only [ite_true]; split <;> rfl)

def sumRow (g : Form m 64 G) (n : Form m 64 N) (z : Form m 165 Z) (_i : Form m 64 I) :
    Operation m 175 (fun t => tap (collect (G t) (N t) (Z t) (I t))) :=
  let guard := Test.both ((z.lt (n.mul g).widen).widen (e:=170))
    ((z.mod g.widen).eq (Form.const 0))
  let tail := Operation.choose guard
    (Operation.fixed (tap .add)) (Operation.fixed (tap .ignore))
  (Operation.choose ((z.eq (Form.const 0)).widen) (Operation.fixed (tap .take)) tail).rename
    (by intro t _;unfold collect;split_ifs <;> rfl)

def sweepRow (n : Form m 40 N) (src : Form m 162 A) (dir : Bool)
    (i : Form m 64 I) (z : Form m 159 Z)
    (op : Operation m 175 (fun t => tap (F t ((Z t-1)/4) (I t)))) :
    Wiring m 179 (fun t => sweep (N t) (A t) dir (F t) (Z t) (I t)) :=
  let r := (z.sub (Form.const 1)).mod (Form.const 4)
  let close := Wiring.choose ((r.eq (Form.const 2)).widen (e:=177))
    (line result (Operation.fixed (.copy (none,shadow))))
    (line carrier (Operation.fixed (.copy (none,transit))))
  let next := branch ((r.eq (Form.const 1)).widen (e:=177)) (line shadow op).widen close
  let move := branch ((r.eq (Form.const 0)).widen (e:=177)) (line transit (pullRow n i dir)).widen next
  branch ((z.eq (Form.const 0)).widen (e:=177))
    (line carrier (Operation.copy (Link.home src))).widen move

end Syntax


end
end Gacs.Paper.Uniform.Live.Parity

