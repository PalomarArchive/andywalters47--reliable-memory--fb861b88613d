module

public import Gacs.Paper.Frontier.Proper
public import Cont.Phantom
public import Cont.Blank

/-! **The word of the next capture and the growth flags of the row, without a task.** `calmGrowth` starts from a `Task`, whose guard reaches
two upper periods back. Here only a stretch and the capture after it are used: the captured word is the output of the machine
(`Finish.native`), and from Process on the row carries the bids of this output. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot
open Gacs.Paper.Frontier.WorkBand Gacs.Paper.Frontier.WorkBand.Cycle
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Control ENNReal Template.Eval
noncomputable section

variable {g : Goal} (j : Stage (Assembly.receiver.design g) g.val) {o : ℤ} {lo hi v : Time} {pivot : ℕ}

/-- **The approval bit**: a live cell which asked and asks again. -/
theorem approved {s : Level} {i : Ten.Input (Control.S s)} {d : Control.D s} {k : Bool} (f : Control.Follows i d) (l : i.center.2.kind.live)
    (lv : d.kind.live) (ask : (i.center.2.req k).on = true) (want : (d.req k).on = true) : d.approval k = true := by
  obtain ⟨x,e⟩ := f.on lv.1
  have r : d.req k = Control.requestsStep i k := by rw [e,Control.put_req]; rfl
  have a : d.approval k = Control.approve i (Control.change i) k := by
    rw [e]
    unfold Control.put
    split <;> rfl
  have c : Control.continuing i (Control.change i) := ⟨l,by have h := f.kind; rwa [h] at lv⟩
  rw [a,Control.approve,← r,want,ask,decide_eq_true c]
  rfl

/-- What the letter in the row asked for. -/
def asked (j : Stage (Assembly.receiver.design g) g.val) (o : ℤ) (lo hi : Time) (k : Bool) : Prop :=
  (atMachine (Ribbon.receiver305 g) j o lo hi).center.2.1.kind.live ∧ ((atMachine (Ribbon.receiver305 g) j o lo hi).center.2.1.req k).on = true

set_option maxHeartbeats 1600000 in
/-- **The flags of the row are the bids of the next word**, if the letter in the row had this bid already. -/
theorem word_flags (b : Stretch j o lo hi pivot) (clip : Caller.Clip j o lo hi v pivot) (cap : captures j.r j.h o v) {k : Bool}
    (ask : asked j o lo hi k) (live : (fromRow j.r j.h o v).2.1.kind.live) (want : ((fromRow j.r j.h o v).2.1.req k).on = true) :
    ∀ t ∈ Set.Icc lo hi, ∀ i < j.s.Q, j.s.process < Ballot.ageAt j (Nineteen.place j.s o i) t →
      (j.cell (j.h (Nineteen.place j.s o i) t)).2.core.val.doomed = false ∧
      (j.cell (j.h (Nineteen.place j.s o i) t)).2.core.val.growing k = true := by
  let a := Ribbon.receiver305 g
  let arg := atMachine a j o lo hi
  have good : j.proper arg := machineClean a j (o:=o) (lo:=lo) (hi:=hi)
  have data := actualFeeds a j b
  have on : 0 < j.s.Q := by have := (stages j.s).1; omega
  have both : ¬(arg.center.2.1.kind = .vac ∨ (issued a j arg).kind = .vac) :=
    of_decide_eq_false ((retire a j b data on).symm.trans (clip.okay 0 on))
  have issue : issued a j arg = (j.U.Tr arg).1 := Finish.issuedExact a j good
  have alive : (j.U.Tr arg).1.kind ≠ .vac := by rw [← issue]; exact (not_or.mp both).2
  have old : arg.center.2.1.kind ≠ .vac := ask.1.1
  have eq := (Finish.native a j b data good old alive clip cap).2
  have same : (fromRow j.r j.h o v).2.1 = (j.U.Tr arg).1 := congrArg (fun y : j.U.S => y.2.1) eq
  rw [same] at want live
  have flag : (j.U.Tr arg).1.approval k = true := by
    obtain ⟨u,uc,_,_,ue,f⟩ := (Assembly.receiver.design g).legal_write (j.n+1) arg (true,j.U.Tr arg) ⟨good.1,rfl⟩
    obtain rfl := ue (Nat.succ_ne_zero _)
    exact approved f ask.1 live ask.2 want
  intro t time i on high
  have m := Decision.afterProcess a j b data good time i on high
  have d : (Eval.marked (j.U.Tr arg).1).doomed = false := by
    have h := (vote_issued a j arg).trans (decide_eq_false both)
    rw [issue] at h
    exact h
  exact ⟨m.1.trans d,(congrFun m.2.1 k).trans (Bool.and_eq_true_iff.mpr ⟨congrArg Bool.not d,flag⟩)⟩

end
end Gacs.Paper.SteadyBirth
