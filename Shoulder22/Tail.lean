module

public import Shoulder22.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Shoulder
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

open Live.Systematic

theorem threshold (s : Level) (cap : 400000000 ≤ s.plan.R) :
    100000000*s.Q < s.compute := by
  have q : 0 < s.Q := lt_of_lt_of_le (by decide) (stages s).1
  exact Nat.mul_lt_mul_of_pos_right
    (lt_of_lt_of_le (by omega : 100000000 < s.plan.R)
      ((Nat.le_mul_of_pos_left _ s.plan.positive).trans
        (Nat.le_mul_of_pos_right _ (Live.many s)))) q

theorem silence (y : Visit) (ok : y.setup = 305) (price : 400000000 ≤ y.s.plan.R)
    (x : Face) (aux word : ℕ) (key : x.member = true) (germ : x.germ = false)
    (late : y.s.U ≤ x.age + 100000000*y.s.Q) (work : x.age < y.s.growing) :
    y.issue aux x word = Live.blank ∧ (Live.clock y.s x.age).closing = false := by
  have large : 300000000*y.s.next.P*y.s.Q + 100000000*y.s.Q ≤
      y.s.plan.R*y.s.next.P*y.s.Q := by
    have one : y.s.Q ≤ y.s.next.P*y.s.Q := Nat.le_mul_of_pos_left _ (Live.many _)
    have many := Nat.mul_le_mul_right y.s.Q (Nat.mul_le_mul_right y.s.next.P price)
    linarith only [one,many]
  have budget : y.s.process + (300000000*y.s.next.P*y.s.Q) ≤ x.age := by
    unfold Level.U Level.stop Level.growing at late
    omega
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


/-- So late in the work period, the protection window is over. -/
theorem windowOver (y : Visit) (ok : y.setup = 305) (price : 400000000 ≤ y.s.plan.R)
    (x : Face) (late : y.s.U ≤ x.age + 100000000*y.s.Q) :
    Gacs.Paper.Uniform.Live.Protection.endAt y ≤ x.age := by
  have large : 300000000*y.s.next.P*y.s.Q + 100000000*y.s.Q ≤
      y.s.plan.R*y.s.next.P*y.s.Q := by
    have one : y.s.Q ≤ y.s.next.P*y.s.Q := Nat.le_mul_of_pos_left _ (Live.many _)
    have many := Nat.mul_le_mul_right y.s.Q (Nat.mul_le_mul_right y.s.next.P price)
    linarith only [one,many]
  have budget : y.s.process + (300000000*y.s.next.P*y.s.Q) ≤ x.age := by
    unfold Level.U Level.stop Level.growing at late
    omega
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

theorem quietEnd {s : Level} (i : Ten.Input View) (aux : ℕ) (advance d : Bool)
    (price : 400000000 ≤ s.plan.R)
    (member : i.center.head.member = true) (germ : i.center.head.germ = false)
    (late : s.U ≤ i.center.head.age + 100000000*s.Q) (work : i.center.head.age < s.growing) :
    (issueWith Live.Recover.Receiver.program s ⟨.guarded,305,aux⟩ i false advance).mail.narrow
       (Slot.box Slot.util d) = i.center.old.narrow (Slot.box Slot.util d) := by
  let v : Visit := ⟨s,i.center.head.addr,305⟩
  obtain ⟨off,closed⟩ := silence v rfl price i.center.head aux i.center.old.votes.order
      member germ late work
  change (Live.clock s i.center.head.age).closing = false at closed
  refine Eq.trans ?_ (Live.Caller.keep i (Live.Caller.route s i) _ (by cases d <;> decide)
    (Live.Caller.cleanUtil s i d))
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_other _ _ _ _ _ _ _ _ (by cases d <;> decide)]
  dsimp only [rawIssue]
  rw [Gacs.Paper.Uniform.Live.Protection.outside
    (fun h => (windowOver v rfl price i.center.head late).not_gt h.2)]
  rw [off]
  simp only [member,ite_true,Live.blank,carrying,Live.hold,closed,Bool.false_eq_true,ite_false,Bool.and_true]
  rfl

/-- At an actual physical input of the word read by e, a member changing a
    digit is executing the program or transferring a *different* Hold bit. -/
theorem lateWriter {j : MachineStage g} (e : j.New) {v q : Time}
    (i : ℕ) (d : Bool)
    (step : PhysicalRead j.A (pitch j e.x i) q v)
    (old : (j.data (pitch j e.x i) q).kind = .member)
    (changed : digit j (pitch j e.x i) v Slot.util d ≠ digit j (pitch j e.x i) q Slot.util d) :
    let age := posAge j (pitch j e.x i) q
    (j.s.compute ≤ age ∧ age < j.s.growing) ∨
    (age = j.s.U-1 ∧ digit j (pitch j e.x i) q Slot.hold d ≠ digit j (pitch j e.x i) q Slot.util d) := by
  let x := pitch j e.x i
  let A := Ribbon.receiver305 g
  let y := Caller.Field.portsAt A.frame j.n (Caller.Field.readAt A j x q)
  have live : (j.data x q).kind.live := by change (j.data (pitch j e.x i) q).kind.live;rw [old];trivial
  have new := (j.physical _ _ _ step.called).remains live
  obtain ⟨aux,adv,cross,cut,⟨faceOld,banked⟩,bits⟩ := exactPorts (a:=A) step.called live.1 new
  have head : y.center.head = Live.face (j.data x q) (Caller.bank A.frame j.n (j.h x q)).fresh := faceOld
  let cfg : Live.Config := ⟨.guarded,305,aux⟩
  have k : Slot.box Slot.util d < Live.Ribbon.count := by cases d <;> decide
  have mem : y.center.head.member = true := by rw [head];exact decide_eq_true old
  dsimp only
  by_cases day : j.s.compute ≤ posAge j x q ∧ posAge j x q < j.s.growing
  · exact .inl day
  have rest : Rest.idleAge j.s y.center.head.age := by
    rw [head]
    change posAge j x q < j.s.compute ∨ j.s.growing ≤ posAge j x q
    omega
  cases hc : cross with
  | false =>
    apply False.elim
    apply changed
    refine (bits _ k).trans (Eq.trans ?_ (congrArg (fun u : Memory => u.narrow (Slot.box Slot.util d)) banked))
    change (issueWith _ j.s cfg y cross adv).mail.narrow _ = y.center.old.narrow _
    rw [hc]
    exact (Live.Caller.before cfg _ rfl mem rest
      (le_trans (show Live.calendarFee 305 ≤ 400000000 by decide)
        (Stage.Pending.room_of_width j.s (Assembly.receiver.room g))) adv d).1
  | true =>
    refine .inr ⟨cut hc,?_⟩
    intro same
    apply changed
    refine (bits _ k).trans (Eq.trans ?_ ((congrArg (fun u : Memory => u.narrow (Slot.box Slot.hold d)) banked).trans same))
    change (issueWith _ j.s cfg y cross adv).mail.narrow _ = y.center.old.narrow _
    rw [hc]
    exact Live.Caller.transfer cfg _ rfl mem rest
      (le_trans (show Live.calendarFee 305 ≤ 400000000 by decide)
        (Stage.Pending.room_of_width j.s (Assembly.receiver.room g))) adv d

theorem dangerous {j : MachineStage g} (e : j.New) {v q : Time}
    (i : ℕ) (d : Bool)
    (step : PhysicalRead j.A (pitch j e.x i) q v)
    (old : (j.data (pitch j e.x i) q).kind = .member)
    (changed : digit j (pitch j e.x i) v Slot.util d ≠ digit j (pitch j e.x i) q Slot.util d) :
    let age := posAge j (pitch j e.x i) q
    (100000000*j.s.Q < min age (j.s.U-age)) ∨
    (age = j.s.U-1 ∧ digit j (pitch j e.x i) q Slot.hold d ≠ digit j (pitch j e.x i) q Slot.util d) := by
  rcases lateWriter e i d step old changed with phase|last
  · have funds : 400000000 ≤ j.s.plan.R := Stage.Pending.room_of_width j.s (Assembly.receiver.room g)
    refine .inl (lt_min ((threshold j.s funds).trans_le phase.1) ?_)
    by_contra! late
    let x := pitch j e.x i
    let A := Ribbon.receiver305 g
    let y := Caller.Field.portsAt A.frame j.n (Caller.Field.readAt A j x q)
    have live : (j.data x q).kind.live := by change (j.data (pitch j e.x i) q).kind.live;rw [old];trivial
    have new := (j.physical _ _ _ step.called).remains live
    obtain ⟨aux,adv,cross,cut,⟨faceOld,banked⟩,bits⟩ := exactPorts (a:=A) step.called live.1 new
    have head : y.center.head = Live.face (j.data x q) (Caller.bank A.frame j.n (j.h x q)).fresh := faceOld
    let cfg : Live.Config := ⟨.guarded,305,aux⟩
    have k : Slot.box Slot.util d < Live.Ribbon.count := by cases d <;> decide
    have mem : y.center.head.member = true := by rw [head];exact decide_eq_true old
    have never : cross = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have h' : posAge j (pitch j e.x i) q = j.s.U-1 := cut h
      have := stages j.s
      have end' := phase.2
      omega
    have germ : y.center.head.germ = false := by
      rw [head]; exact decide_eq_false (by change (j.data (pitch j e.x i) q).kind ≠ .germ; rw [old];decide)
    have work : y.center.head.age < j.s.growing := by rw [head];exact phase.2
    have lim : j.s.U ≤ y.center.head.age + 100000000*j.s.Q := by
      rw [head];change j.s.U ≤ posAge j (pitch j e.x i) q + 100000000*j.s.Q;omega
    apply changed
    refine (bits _ k).trans (Eq.trans ?_ (congrArg (fun u : Memory => u.narrow (Slot.box Slot.util d)) banked))
    change (issueWith _ j.s cfg y cross adv).mail.narrow _ = y.center.old.narrow _
    rw [never]; exact quietEnd y aux adv d funds mem germ lim work
  exact .inr last
end
end Gacs.Paper.Frontier.Cradle.Glass.Shoulder
