module

public import Gacs.Paper.Frontier.CurtainBallotGoal
public import Gacs.Paper.Frontier.CurtainPitch
public import Gacs.Paper.Frontier.CurtainHold

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
variable {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow}
    {k i l r : ℕ} {s : Level} {t v a b u w : Time}

/-- Traverse the switches of the actual cell. Each change between
grid dates comes from a call on the old center. That call preserves
the physical bank on both the bottom and all decoded floors. -/
theorem saved : BallotGoal := by
  intro g K A ε J e a t k u v h first on low uv vt ell posted early bit
  let x := point J e.y k
  let idx := Slot.box (Live.Caller.Ballots.target ell) bit
  let read := Caller.Field.pin A J idx
  have small : idx < Live.Ribbon.count := by
    have := (Live.Caller.Ballots.bothSpare bit ell).1
    change idx < Slot.boxes at this
    exact this.trans_le (by decide)
  have au : a ≤ u := le_self_add.trans low
  have run := h.1.during au uv vt.le
  obtain ⟨l⟩ := PairGrid.build J.ground.regular.finite x x uv
  have each (i : ℕ) (bound : i ≤ l.n) :
      read (J.h x (l.date i)) = read (J.h x u) := by
    induction i with
    | zero => rw [l.first]
    | succ i ih =>
      have prev := Nat.le_of_succ_le bound
      refine Eq.trans ?_ (ih prev)
      by_cases same : J.h x (l.date (i+1)) = J.h x (l.date i)
      · exact congrArg read same
      obtain ⟨w,act,eq⟩ := PairGrid.active (A:=J.A) l run bound same
      have held : J.h x w = J.h x (l.date i) := eq
      have left := (l.point prev).1
      have right := (l.point prev).2.1
      have hot := posted.trans (clock h low left (right.trans vt.le))
      have cool := (clock h (low.trans left) right vt.le).trans_lt early
      have live : (J.cell (J.h x (l.date i))).2.kind = .member :=
        run.live _ ⟨left,right⟩
      have kept : (J.cell (J.h x (l.date (i+1)))).2.kind = .member :=
        run.live _ ⟨(l.point bound).1,(l.point bound).2.1⟩
      have off : (A.frame.cell J.n (J.h x w)).2.core.val.age.val ≠ J.s.U-1 := by
        rw [held]
        exact (h.2.1 _ ⟨au.trans left,right.trans_lt vt⟩).ne
      obtain ⟨aux,adv,⟨head,old⟩,bits⟩ := Caller.Field.fullStep (n:=J.n) A act.called
        (show (J.cell (J.h x (l.date (i+1)))).2.kind.live by rw [kept];decide) off
      let z := Caller.Field.sampleAt A J e.y k w
      have face : z.center.head = Live.face (J.cell (J.h x (l.date i))).2
          (Caller.bank A.frame J.n (J.h x (l.date i))).fresh := by
        rw [← held];exact head
      have sameMem : z.center.old = Caller.bank A.frame J.n (J.h x (l.date i)) := by
        rw [← held];exact old
      have site := atPitch (Gap15.affordable (Stage.Pending.room_of_width J.s A.margins.smallGap))
        h first on ⟨au.trans left,right.trans vt.le⟩
      have reply := Live.Caller.Ballots.keepBoth (l:=ell) bit
        (Caller.Field.charge A J) A.scale on z aux adv
        (by rw [face];exact decide_eq_true live)
        (by rw [face];exact site)
        (by rw [face];rfl) cool hot
      rw [sameMem] at reply
      exact (bits idx small).trans reply
  have good := each _ le_rfl
  rw [l.last] at good
  exact good

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain

