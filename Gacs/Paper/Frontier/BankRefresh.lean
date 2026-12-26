module

public import Gacs.Paper.Uniform.LiveSame23
public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Frontier.BankCoin
public import Gacs.Paper.Frontier.BankRest

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Banks
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 1100000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi t v q : Time}
    {i k pivot : ℕ} {r : Fin 3}

open Loading.Serving Pulse Pulse.BusRun
open scoped Control
variable (b : Stretch j o lo hi pivot)
variable {d e n u z l : ℕ}
open Parity.Height Cycle.Deposit

open Systematic
def initial (k : ℕ) := ∃ bit, k = Slot.box Slot.hold bit ∨ k = Slot.box drawSlot bit

theorem original (k : ℕ) (h : initial k) : own k := by
  obtain ⟨bit,g|g⟩ := h <;> subst k <;> cases bit <;> unfold own <;> decide

theorem reloading (s : Level) (I : Ten.Input View) (c : Live.Config) (march : Bool)
    (member : I.center.head.member = true) (germ : I.center.head.germ = false)
    (mode : c.mode = .guarded) (kept : I.center.old.votes.order % 4 ≠ 1)
    (l : s.process ≤ I.center.head.age) (r : I.center.head.age < s.growing)
    (off : I.center.head.age < Protection.begin (TailRails.station s I c))
    (early : initial k) :
    TailRails.result s c I march k = I.center.old.narrow k := by
  let w := TailRails.station s I c
  let q := w.repair (I.center.old.votes.order % 4 == 3) (I.center.head.age - s.process)
  have task : w.issue c.upperUtility I.center.head I.center.old.votes.order = q := by
    rw [Live.Visit.issue,ite_eq_left (show w.s.process ≤ I.center.head.age ∧
      I.center.head.age < w.s.growing from ⟨l,r⟩),Live.Visit.proc]
    simp only [germ,Bool.false_and,Bool.false_eq_true,ite_false,member,Bool.not_true,
      beq_iff_eq,ite_eq_right kept]
    have due : I.center.head.age - w.s.process < w.refreshCost := by
      change I.center.head.age < s.process + w.refreshCost at off
      change I.center.head.age - s.process < _
      omega
    rw [ite_eq_left due]
    rfl
  let u := Gacs.Paper.Uniform.Live.Deck23.lanesOf s (ports I View.card) {}
  let z := (carrying s I q.leg (q.assign u) march).2
  have toRun : TailRails.result s c I march = TailRails.lanes I (merge (mirror z) {}) := by
    have close : (Live.clock s I.center.head.age).closing = false := decide_eq_false (by omega)
    have day : s.compute ≤ I.center.head.age := by have := stages s;omega
    dsimp only [w,TailRails.station] at task
    unfold TailRails.station at off
    dsimp only [TailRails.result]
    rw [Gacs.Paper.Uniform.Live.Deck23.issue_late _ _ _ _ _ _ _ day]
    dsimp only [rawIssue]
    rw [Protection.route,ite_eq_right (by rw [Bool.and_eq_true,decide_eq_true_eq]
                                          exact fun h => off.not_ge h.2.1)]
    rw [task]
    simp only [member,mode,show (Reading.guarded == Reading.guarded) = true from rfl,ite_true,Bool.false_and,Live.hold,close,Bool.false_eq_true,ite_false,
      Gacs.Paper.Uniform.Live.Deck23.stage_late _ _ day]
    have idle : order q.pending = {} := (refresh false w _ _).2.2
    have eq : narrowRow z ((q.pending.map Recover.Receiver.program).getD {}) q.pending =
        merge (mirror z) (order q.pending) := by cases q.pending <;> rfl
    exact congrArg (TailRails.lanes I) (eq.trans (by rw [idle]))
  have ok := original _ early
  have idle : clearAt (mirror z) k := by
    obtain ⟨bit,h|h⟩ := early <;> subst k
    · obtain ⟨safe,quiet,_⟩ := show bare bit q from refresh bit w _ _
      have no := link s (ports I View.card) ok
      have g := Prod.mk.inj ((Proc.courier (q.assign u) s I q.leg march safe).trans (quiet u))
      change z.move _ = _ ∧ z.action _ = _ at g
      simp [clearAt,mirror,g.1,g.2,show u.move _ = _ from no.2.1,show u.action _ = _ from no.2.2]
    have no : sharedSlot (Slot.box drawSlot bit) = false := by cases bit <;> decide
    simp [clearAt,mirror,no]
  obtain ⟨p,m,f⟩ := noRow (w:={}) idle rfl
  rw [toRun,action I _ ok p m,f];rfl

include b in
theorem baseQuiet (arm : Crossing.received a j o lo hi false)
    (on : i < j.s.Q) (early : initial k) :
    Loading.Serving.fixed j o lo hi i j.s.process (Protection.begin (visit j.s 0))
      (Loading.Serving.pin j k) := by
  intro q v l h call day last
  have time : q ∈ Set.Icc lo hi := ⟨l.le,call.before.le.trans h⟩
  have still : (j.cell (j.h (point j o i) v)).2.kind = .member :=
    ((b.strip.rows v ⟨(l.trans call.before).le,h⟩).2.2 _ on).2
  obtain ⟨c,I,march,mode,setup,live,germ,_,age,old,rows⟩ :=
    Crossing.actual a j (x:=j.h (point j o i) q) ⟨_,rfl,call.called⟩
      (show (j.cell (j.h (point j o i) v)).2.kind.live by rw [still];decide)
      ((b.strip.rows _ time).2.2 _ on).2 (Ballot.notCut b.strip on b.time _ time)
  change I.center.head.age = heightAt j o i q at age
  have paid : 2 ≤ (Crossing.memory a j o i q).votes.order % 4 := (arm i on q time).2 day
  have kept : I.center.old.votes.order % 4 ≠ 1 := by
    rw [old]
    exact fun e => (by rw [show (Crossing.memory a j o i q).votes.order % 4 = 1 from e] at paid;omega)
  have stop : Protection.begin (visit j.s 0) ≤ Crossing.doneAt j.s := by
    unfold Crossing.doneAt Crossing.commitAt Protection.endAt
    change Protection.begin (visit j.s 0) ≤ Protection.begin (visit j.s 0) + _ + _
    omega
  refine (rows k (count (original _ early))).trans ?_
  refine Eq.trans ?_ (congrArg (fun x : Live.Memory => x.narrow k) old)
  apply reloading j.s I c march live germ mode kept (by rw [age];exact day)
    (by rw [age];exact (last.trans_le stop).trans (Crossing.funded a j)) _ early
  rw [age,TailRails.station,setup]
  exact last

end
end Gacs.Paper.Frontier.WorkBand.Banks
