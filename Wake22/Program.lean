module

public import Wake22.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Wake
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


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Shoulder (digit)

open Live.Systematic

theorem offProgram (y : Visit) (ok : y.setup = 305)
    (x : Face) (aux word : ℕ) (key : x.member = true) (germ : x.germ = false)
    (budget : y.s.process + 300000000*y.s.next.P*y.s.Q ≤ x.age) (work : x.age < y.s.growing) :
    y.issue aux x word = Live.blank ∧ (Live.clock y.s x.age).closing = false := by
  have endDate : y.s.process + y.total ≤ x.age := by
    have h := y.overall
    rw [ok] at h
    exact (Nat.add_le_add_left
      (h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (by decide : procFee 305 ≤ 300000000)))) _).trans budget
  have base : y.s.process ≤ x.age := by omega
  refine ⟨?_,decide_eq_false (by omega : ¬x.age+1=y.s.process)⟩
  rw [Visit.issue,ite_eq_left ⟨base,work⟩,Visit.proc]
  simp only [key,germ,Bool.false_and,Bool.not_true,ite_false,Bool.false_eq_true]
  split
  · have inc : y.s.P ≤ y.s.next.P := by
      change y.s.P ≤ Eleven.P y.s.plan.R (y.s.n+1)
      rw [(Eleven.pack_eq y.s.plan y.s.n).2]
      exact Nat.le_mul_of_pos_left _ (Eleven.lengths y.s.plan y.s.n).1
    have q : 0 < y.s.Q := by have := (stages y.s).1;omega
    have extra : y.s.P+1 ≤ 300000000*y.s.next.P := by have := Live.many y.s;omega
    have p : y.s.P < (x.age-y.s.process)/y.s.Q :=
      (Nat.le_div_iff_mul_le q).mpr ((Nat.mul_le_mul_right _ extra).trans (by omega))
    rw [Visit.wipe,ite_eq_right (by rw [beq_iff_eq];omega),ite_eq_right (not_le.mpr p)]
  · unfold Visit.total at endDate
    rw [ite_eq_right (by omega : ¬ x.age-y.s.process < y.refreshCost)]
    unfold Visit.after Visit.displays
    have huge := (stages y.s).1;dsimp only; split_ifs <;> first | rfl | omega


/-- Past the budget of the program, the protection window is over. -/
theorem windowOver (y : Visit) (ok : y.setup = 305) (x : Face)
    (budget : y.s.process + 300000000*y.s.next.P*y.s.Q ≤ x.age) :
    Gacs.Paper.Uniform.Live.Protection.endAt y ≤ x.age := by
  have endDate : y.s.process + y.total ≤ x.age := by
    have h := y.overall
    rw [ok] at h
    exact (Nat.add_le_add_left
      (h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (by decide : procFee 305 ≤ 300000000)))) _).trans budget
  unfold Gacs.Paper.Uniform.Live.Protection.endAt Gacs.Paper.Uniform.Live.Protection.cut
    Gacs.Paper.Uniform.Live.Protection.begin
  unfold Visit.total at endDate
  omega

theorem stopped {s : Level} (i : Ten.Input View) (aux : ℕ) (advance : Bool)
    (member : i.center.head.member = true) (germ : i.center.head.germ = false)
    (late : limit s ≤ i.center.head.age) (work : i.center.head.age < s.growing) :
    (issueWith Live.Recover.Receiver.program s ⟨.guarded,305,aux⟩ i false advance).mail.narrow =
       Live.Caller.copyLane i (Live.Caller.route s i) := by
  let v : Visit := ⟨s,i.center.head.addr,305⟩
  obtain ⟨off,closed⟩ := offProgram v rfl i.center.head aux i.center.old.votes.order
      member germ late work
  change (Live.clock s i.center.head.age).closing = false at closed
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_late _ _ _ _ _ _ _ (le_trans (le_trans (by have := stages s; omega) (show s.process ≤ limit s from Nat.le_add_right _ _)) late)]
  dsimp only [rawIssue]
  rw [Gacs.Paper.Uniform.Live.Protection.outside
    (fun h => (windowOver v rfl i.center.head late).not_gt h.2)]
  rw [off]
  simp only [member,ite_true,Live.blank,carrying,Live.hold,closed,Bool.false_eq_true,ite_false,Bool.and_true]
  rfl

/-- The program is silent before Compute and past its actual budget.
    The finish instruction may copy the old Hold onto Util. -/
theorem memberStill (e : j.New) (i : ℕ) (d : Bool)
    (step : PhysicalRead j.A (pitch j e.x i) q v)
    (old : (j.data (pitch j e.x i) q).kind = .member)
    (off : ¬ (j.s.compute ≤ posAge j (pitch j e.x i) q ∧
      posAge j (pitch j e.x i) q < limit j.s))
    (eq : digit j (pitch j e.x i) q Slot.hold d = digit j (pitch j e.x i) q Slot.util d) :
    digit j (pitch j e.x i) v Slot.hold d = digit j (pitch j e.x i) q Slot.hold d ∧
    digit j (pitch j e.x i) v Slot.util d = digit j (pitch j e.x i) q Slot.util d := by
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
  have k' : Slot.box Slot.util d < Live.Ribbon.count := by cases d <;> decide
  have oldHold := congrArg (fun u : Memory => u.narrow (Slot.box Slot.hold d)) banked
  have oldUtil := congrArg (fun u : Memory => u.narrow (Slot.box Slot.util d)) banked
  have hold := bits _ k
  have util := bits _ k'
  change _ = (issueWith _ j.s cfg y cross adv).mail.narrow _ at hold util
  by_cases rest : Rest.idleAge j.s y.center.head.age
  · cases hc : cross with
    | false =>
      rw [hc] at hold util
      have keep := Live.Caller.before (same:=false) cfg Live.Recover.Receiver.program rfl mem rest
        (le_trans (show Live.calendarFee 305 ≤ 400000000 by decide)
        (Stage.Pending.room_of_width j.s (Assembly.receiver.room g))) adv d
      exact ⟨hold.trans (keep.2.trans oldHold),util.trans (keep.1.trans oldUtil)⟩
    | true =>
      rw [hc] at hold util
      have give := Live.Caller.transfer (same:=false) cfg Live.Recover.Receiver.program rfl mem rest
        (le_trans (show Live.calendarFee 305 ≤ 400000000 by decide)
        (Stage.Pending.room_of_width j.s (Assembly.receiver.room g))) adv d
      rw [Live.Caller.idle cfg rfl mem rest
        (le_trans (show Live.calendarFee 305 ≤ 400000000 by decide)
        (Stage.Pending.room_of_width j.s (Assembly.receiver.room g))) (slot:=by cases d <;> decide)] at hold
      have keep := Live.Caller.keep y _ _ (by cases d <;> decide) (Twin.finishHold j.s y d)
      exact ⟨hold.trans (keep.trans oldHold),util.trans (give.trans (oldHold.trans eq))⟩
  unfold Rest.idleAge at rest
  have work : y.center.head.age < j.s.growing := lt_of_not_ge (fun h => rest (.inr h))
  have germ : y.center.head.germ = false := by
    rw [head]
    exact decide_eq_false (by change (j.data (pitch j e.x i) q).kind ≠ .germ; rw [old];decide)
  have late : limit j.s ≤ y.center.head.age := by omega
  have never : cross = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have h' : posAge j (pitch j e.x i) q = j.s.U-1 := cut h
    have := stages j.s
    omega
  have blank := stopped y aux adv mem germ late work
  unfold cfg at hold util
  rw [never,blank] at hold util
  have kept := Live.Caller.keep y _ _ (by cases d <;> decide) (Live.Caller.cleanHold j.s y d)
  have kept' := Live.Caller.keep y _ _ (by cases d <;> decide) (Live.Caller.cleanUtil j.s y d)
  exact ⟨hold.trans (kept.trans oldHold),util.trans (kept'.trans oldUtil)⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Wake
