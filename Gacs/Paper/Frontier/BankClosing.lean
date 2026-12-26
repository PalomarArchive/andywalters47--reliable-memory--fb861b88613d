module

public import Gacs.Paper.Uniform.LiveSame23
public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Frontier.BankLater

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

variable {s : Level}
def chosen (x : Thread) (bit : Bool) :=
  Live.majority (x (Slot.box (Slot.vote 0) bit))
    (x (Slot.box (Slot.vote 1) bit)) (x (Slot.box (Slot.vote 2) bit))

theorem finalCall {z : Ten.Input View} (room : 400000000 ≤ s.plan.R)
    (mem : z.center.head.member = true) (last : z.center.head.age+1 = s.process)
    (adv : Bool) (bit : Bool) :
    let y := TailRails.result s (cfg s) z adv
    y (Slot.box Slot.hold bit) = Banks.chosen z.center.old.narrow bit ∧
      (∀ k, own k → 10 ≤ k → y k = z.center.old.narrow k) := by
  have day : s.compute ≤ z.center.head.age := by have := stages s;omega
  have task : (⟨s,z.center.head.addr,305⟩ : Live.Visit).issue (cfg s).upperUtility
      z.center.head z.center.old.votes.order = Live.blank := by
    rw [Visit.issue,ite_eq_right (fun h => (show z.center.head.age < s.process by omega).not_ge h.1),ite_eq_left mem]
    exact blankLast s room _ last
  have closing : (Live.clock s z.center.head.age).closing = true := decide_eq_true last
  let u := Gacs.Paper.Uniform.Live.Deck23.lanesOf s (ports z View.card) {}
  let m := u.majority Slot.hold (Slot.vote 0) (Slot.vote 1) (Slot.vote 2)
  let w := Live.merge (mirror m) {}
  have issued : TailRails.result s (cfg s) z adv = TailRails.lanes z w := by
    dsimp only [TailRails.result]
    rw [Gacs.Paper.Uniform.Live.Deck23.issue_late _ _ _ _ _ _ _ day]
    dsimp only [rawIssue]
    rw [Protection.before (show z.center.head.age < s.process by omega)]
    change (⟨s,z.center.head.addr,(cfg s).setup⟩ : Live.Visit).issue _ _ _ = _ at task
    simp only [show ((cfg s).mode == Reading.guarded) = true from rfl,task,mem,ite_true,Live.hold,closing,Bool.false_and,Bool.false_eq_true,ite_false,
      Gacs.Paper.Uniform.Live.Deck23.stage_late _ _ day]
    rfl
  dsimp only
  rw [issued]
  have hm (k : ℕ) (ok : own k) : w.move k = none := by
    have h : m.move k = none := (link s (ports z View.card) ok).2.1
    change (if sharedSlot k then m.move k else none) = none
    simp [h]
  have ownHold : own (Slot.box Slot.hold bit) := store Slot.hold (Or.inl (by decide)) bit
  constructor
  · rw [action _ _ ownHold rfl (hm _ ownHold)]
    cases bit <;> rfl
  intro k ok late
  rw [action _ _ ok rfl (hm _ ok)]
  have same : m.action k = u.action k := by
    have a : k ≠ Slot.box Slot.hold true := by change k ≠ 9;omega
    have b : k ≠ Slot.box Slot.hold false := by change k ≠ 8;omega
    simp only [m,Orders.majority,Orders.act,ite_eq_right a,ite_eq_right b]
  have kept : u.action k = .keep := (link s (ports z View.card) ok).2.2
  have f : w.action k = .keep := by
    change (if sharedSlot k then m.action k else .keep) = _
    simp [same,kept]
  rw [f];rfl

variable (on : i < j.s.Q)
include b on

theorem crossed (l : lo < q) (h : v ≤ hi) (call : PhysicalRead j.A (point j o i) q v)
    (last : heightAt j o i q + 1 = j.s.process) (bit : Bool) :
    plane j o v i (Slot.box Slot.hold bit) = Banks.chosen (plane j o q i) bit ∧
      (∀ k, own k → 10 ≤ k → plane j o v i k = plane j o q i k) := by
  have y := observed a j b on l h call
  obtain ⟨adv,out⟩ := y.out
  have f := finalCall (s:=j.s) b.room y.member (by rw [y.day];exact last) adv bit
  dsimp only at f
  rw [y.old] at f
  exact ⟨(out _ (count (store Slot.hold (Or.inl (by decide)) bit))).trans f.1,
    fun k ok e => (out k (count ok)).trans (f.2 k ok e)⟩

theorem saved (c : Option (Fin 3)) (bit : Bool) :
    Loading.Serving.fixed j o lo hi i (start j.s c+Pulse.fee j.s) j.s.process
      (Loading.Serving.pin j (Slot.box (slot c) bit)) := by
  intro q v l h call left right
  have key := store _ (slotBound c) bit
  rcases Nat.eq_or_lt_of_le (show heightAt j o i q+1 ≤ j.s.process from right) with eq|early'
  · exact (crossed a j b on l h call eq bit).2 _ key (by
      have := watching c bit; unfold watched at this;omega)
  obtain ⟨p,job,ok⟩ := calendar c bit on a.scale left
  have start₀ := (paid j.s b.room c).1
  exact unchangedAt a j (early a j b on l h call (by omega) early' job) key ok

end
end Gacs.Paper.Frontier.WorkBand.Banks
