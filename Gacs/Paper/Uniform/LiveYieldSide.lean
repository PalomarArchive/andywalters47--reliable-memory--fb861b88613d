module

public import Gacs.Paper.Uniform.LiveVoteWrite

/-! §19.5. The unmasked operand of a systematic vote is the
next physical tape bit. Neither a column oracle nor a virtual
synchronous transfer is needed. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval

open Frontier
variable {s : Level} {p : Plan} {m : ℕ} {v : Literal p m} {d : Seed s}
    {x i : ℤ} {y : Wave.Triple s} {t : ℕ}

variable {root : Turn.seat s.next x = 0} {r : Fin 3}


theorem litSide (c : Turn.rowAt d.paint (Turn.Powered.controls (d.line v t)) t)
    (x i : ℤ) :
    (Access.side true (d.site v x t i).blur).head.live = true ∧
    (Access.side true (d.site v x t i).blur).bit =
      (current (d.site v x t (i+1)).blur).bit := by
  let z := d.site v x t i
  have live : (z.old.side true).2.kind.live := by
    have m : (z.old.side true).2.kind = .member := (c _).here
    rw [m]; decide
  have on : Access.on true z.blur := by
    rw [Access.on,Access.seen,Sample.seen,Control.masked]
    simp only [ite_eq_left live]
    exact live
  refine ⟨(Access.sensed true z.blur).2.1.trans (decide_eq_true on),?_⟩
  have bit : (Access.side true z.blur).bit =
      (true && decide (Desk.tape (Table.data .right z.blur) 1 = Nine.binaryLetter true)) := by
    simp only [Access.side,looks,examine,Access.old]
    rw [decide_eq_true (show ((Control.masked z.blur.old).side true).2.kind.live from on)]
    rfl
  rw [bit,(Seed.coupled c x i).2]
  rfl

private theorem early (z : Sample) (k : Eval.age z < z.s.process) :
    Access.cut z.blur = false := by
  rw [Access.cut,decide_eq_false_iff_not]
  intro rule
  have late := rule.1.1
  change Eval.age z = z.s.U - 1 at late
  have := stages z.s
  omega

def outputSource (v : Literal p m) (d : Seed s) (x i : ℤ) (t : ℕ) :=
  (current (d.site v x t (i+1)).blur).bit

def bankAt (v : Literal p m) (d : Seed s) (x i : ℤ) (t : ℕ) (r : Fin 3) :=
  (d.memo v x t i).narrow (dest r)

set_option maxHeartbeats 900000 in
theorem voteOn (codec : p.codec = wires) (fund : Funded v (task y))
    (c : Turn.rowAt d.paint (Turn.Powered.controls (d.line v t)) t)
    (seat : Turn.seat s.next x = 0) (a : Wave.inside s.next i)
    (late : s.next.compute ≤ Wave.count s.next i t)
    (k : Wave.count s.next i t < s.next.process) :
    bankAt v d x i (t+1) r =
      if hits r ((⟨s.next,i,p.setup⟩ : Visit).compute (clock s.next (Wave.count s.next i t)))
      then outputSource v d x i t else bankAt v d x i t r := by
  let z := d.site v x t i
  have stage := stages s.next
  have age : (current z.blur).head.age = Wave.count s.next i t :=
    (Seed.located c seat a).2.trans (Nat.mod_eq_of_lt (by omega))
  have pre : (current z.blur).head.age < s.next.process := age ▸ k
  have addr : (current z.blur).head.addr = i := (Seed.located c seat a).1
  have member : (current z.blur).head.member = true := by
    change decide (z.data.center.2.1.kind = .member) = true
    exact decide_eq_true (Seed.member c x i)
  have read := litSide c x i
  have reach : dest r < Ribbon.count := by unfold dest Slot.vote Ribbon.count; omega
  have h := (Seed.returned c x i fund).narrow _ reach
  unfold bankAt Seed.memo
  rw [h,Access.reply,early z pre,codec]
  refine (drives r (looks (input z.blur)) (adv z.blur) _ (p.cfg z.s) member (age.symm ▸ late) pre read.1).trans ?_
  change (if hits r ((⟨s.next,(current z.blur).head.addr,p.setup⟩ : Visit).compute
    (clock s.next (current z.blur).head.age))
    then (Access.side true z.blur).bit else (current z.blur).old.narrow (dest r)) = _
  rw [addr,age,read.2]; rfl


end
end Gacs.Paper.Uniform.Live.Systematic
