module

public import Twin22.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Twin
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}

open Shoulder (digit)
variable {e : j.New} {d : Bool}

open Live.Systematic
theorem quietHold {s : Level} (i : Ten.Input View) (aux : ℕ) (advance d : Bool)
    (price : 400000000 ≤ s.plan.R)
    (member : i.center.head.member = true) (germ : i.center.head.germ = false)
    (late : s.U ≤ i.center.head.age + 100000000*s.Q) (work : i.center.head.age < s.growing) :
    (issueWith Live.Recover.Receiver.program s ⟨.guarded,305,aux⟩ i false advance).mail.narrow
       (Slot.box Slot.hold d) = i.center.old.narrow (Slot.box Slot.hold d) := by
  let v : Visit := ⟨s,i.center.head.addr,305⟩
  obtain ⟨off,closed⟩ := Shoulder.silence v rfl price i.center.head aux i.center.old.votes.order
      member germ late work
  change (Live.clock s i.center.head.age).closing = false at closed
  refine Eq.trans ?_ (Live.Caller.keep i (Live.Caller.route s i) _ (by cases d <;> decide)
    (Live.Caller.cleanHold s i d))
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_other _ _ _ _ _ _ _ _ (by cases d <;> decide)]
  dsimp only [rawIssue]
  rw [Gacs.Paper.Uniform.Live.Protection.outside
    (fun h => (Shoulder.windowOver v rfl price i.center.head late).not_gt h.2)]
  rw [off]
  simp only [member,ite_true,Live.blank,carrying,Live.hold,closed,Bool.false_eq_true,ite_false,Bool.and_true]
  rfl

/-- Finish copies from Hold, without changing Hold itself. -/
theorem finishHold (s : Level) (y : Ten.Input View) (d : Bool) :
    Systematic.quiet (Live.finish (Live.Caller.route s y)) (Slot.box Slot.hold d) := by
  cases d <;> exact Live.Caller.cleanHold s y _

/-- A member standing at the paid pitch, including one that only writes
    Hold. The phase restriction concerns the actual input of this call. -/
theorem memberHold (e : j.New) (i : ℕ) (d : Bool)
    (step : PhysicalRead j.A (pitch j e.x i) q v)
    (old : (j.data (pitch j e.x i) q).kind = .member)
    (low : let age := posAge j (pitch j e.x i) q
           min age (j.s.U-age) ≤ 100000000*j.s.Q) :
    digit j (pitch j e.x i) v Slot.hold d = digit j (pitch j e.x i) q Slot.hold d := by
  let x := pitch j e.x i
  let A := Ribbon.receiver305 g
  let y := Caller.Field.portsAt A.frame j.n (Caller.Field.readAt A j x q)
  have live : (j.data x q).kind.live := by change (j.data (pitch j e.x i) q).kind.live;rw [old];trivial
  have new := (j.physical _ _ _ step.called).remains live
  obtain ⟨aux,adv,cross,cut,⟨faceOld,banked⟩,bits⟩ := exactPorts (a:=A) step.called live.1 new
  have head : y.center.head = Live.face (j.data x q) (Caller.bank A.frame j.n (j.h x q)).fresh := faceOld
  let cfg : Live.Config := ⟨.guarded,305,aux⟩
  have k : Slot.box Slot.hold d < Live.Ribbon.count := by cases d <;> decide
  have mem : y.center.head.member = true := by rw [head];exact decide_eq_true old
  have age : y.center.head.age = posAge j (pitch j e.x i) q := by rw [head];rfl
  refine (bits _ k).trans (Eq.trans ?_ (congrArg (fun u : Memory => u.narrow (Slot.box Slot.hold d)) banked))
  change (issueWith _ j.s cfg y cross adv).mail.narrow _ = y.center.old.narrow _
  by_cases rest : Rest.idleAge j.s y.center.head.age
  · rw [Live.Caller.idle cfg rfl mem rest
      (le_trans (show Live.calendarFee 305 ≤ 400000000 by decide)
      (Stage.Pending.room_of_width j.s (Assembly.receiver.room g)))]
    · cases cross
      · exact Live.Caller.keep _ _ _ (by cases d <;> decide) (Live.Caller.cleanHold j.s y d)
      exact Live.Caller.keep _ _ _ (by cases d <;> decide) (finishHold j.s y d)
    · cases d <;> decide
  have funds : 400000000 ≤ j.s.plan.R := Stage.Pending.room_of_width j.s A.margins.smallGap
  unfold Rest.idleAge at rest
  have work : y.center.head.age < j.s.growing := lt_of_not_ge (fun h => rest (.inr h))
  have germ : y.center.head.germ = false := by
    rw [head]
    exact decide_eq_false (by change (j.data (pitch j e.x i) q).kind ≠ .germ; rw [old];decide)
  have late : j.s.U ≤ y.center.head.age + 100000000*j.s.Q := by
    have := Shoulder.threshold j.s funds
    dsimp only at low
    omega
  have never : cross = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have h' : posAge j (pitch j e.x i) q = j.s.U-1 := cut h
    have := stages j.s
    omega
  rw [never]
  exact quietHold y aux adv d funds mem germ late work

theorem memberPair (e : j.New) (i : ℕ) (d : Bool)
    (step : PhysicalRead j.A (pitch j e.x i) q v)
    (old : (j.data (pitch j e.x i) q).kind = .member)
    (low : let age := posAge j (pitch j e.x i) q
           min age (j.s.U-age) ≤ 100000000*j.s.Q)
    (eq : digit j (pitch j e.x i) q Slot.hold d = digit j (pitch j e.x i) q Slot.util d) :
    digit j (pitch j e.x i) v Slot.hold d = digit j (pitch j e.x i) v Slot.util d := by
  rw [memberHold e i d step old low,eq]
  symm
  by_contra changed
  rcases Shoulder.dangerous e i d step old changed with deep|⟨_,different⟩
  · exact low.not_gt deep
  exact different eq

end
end Gacs.Paper.Frontier.Cradle.Glass.Twin
