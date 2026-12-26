module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Frontier.DuetReserveRoute

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}
open Splice
variable {b : Bool} {u v₀ w : Time} {r : ℕ}
open Ribbon RS
variable {l : Fin 3} {z : ℕ}
open Gap15 Seventeen.Locus
variable {h : Time}

variable {p₀ : ℕ}


namespace Storage
open Live.Desk.Wave.LocalCopy

def separate (d : Bool) (u : Live.Task) : Prop :=
  offAddress d u.leg ∧ u.assign = id ∧
    (u.pending.map (fun z => scalarJob z (Emergence.program z).narrow)).getD {} = {}

theorem idle (d : Bool) : separate d Live.blank :=
  ⟨fun _ h => by contradiction,rfl,rfl⟩

theorem safeLift (v : Visit) (k : ℕ) (off : ¬finalCall v k) (d : Bool) :
    separate d (v.lift k) := by
  unfold Visit.lift
  dsimp only
  split
  · split
    · exact ⟨(spreadSafe (d:=d) v.s _ _).1,rfl,rfl⟩
    split
    · exact ⟨fun _ h => by contradiction,rfl,rfl⟩
    exact ⟨(spreadSafe (d:=d) v.s _ _).2,rfl,rfl⟩
  split
  next h =>
    have j := Bool.and_eq_true_iff.mp h
    exact False.elim (off ⟨beq_iff_eq.mp j.1,of_decide_eq_true j.2⟩)
  exact idle d

theorem safePort (s : Level) (y : Ten.Input View) (mode : Reading) (adv : Bool)
    {leg : Option Leg} (free : offAddress d leg) :
    Systematic.quiet (carrying s y leg (if mode == .guarded then Deck23.stage s y
        else send s mode (ports y View.card) {}) adv).2
      (Slot.box Slot.util d) := by
  have old : Systematic.quiet (if mode == .guarded then Deck23.stage s y
      else send s mode (ports y View.card) {}) (Slot.box Slot.util d) := by
    split
    · exact Live.Caller.cleanUtil s y d
    · exact Systematic.silent s mode (ports y View.card) (watched d)
  have empty : (if mode == .guarded then Deck23.stage s y
      else send s mode (ports y View.card) {}).put = none := by
    split
    · exact (Deck23.stage_only s y).1
    · exact (Mail.mailOnly s (ports y View.card) mode).1
  cases leg with
  | none => exact old
  | some u =>
    cases adv
    · exact old
    have h : quietPort (if mode == .guarded then Deck23.stage s y
        else send s mode (ports y View.card) {}) (.bank (Slot.box Slot.util d)) :=
      ⟨by simp [empty],Prod.ext old.1 old.2⟩
    exact Prod.mk.inj (carry h (free u rfl) s (wavePorts y u.route.travel)).2

theorem reserve : ReserveGoal := by
  intro s cfg y cross adv vis mem off forbid d
  let task := vis.issue cfg.upperUtility y.center.head y.center.old.votes.order
  have guarded : separate d task := by
    unfold task
    rw [Visit.issue]
    split
    next h =>
      rw [Visit.proc]
      split
      next e =>
        have e₀ := Bool.and_eq_true_iff.mp e
        rw [Rain.mark,ite_eq_right (by rw [off];decide)]
        exact safeLift vis _ (forbid e₀.1 (of_decide_eq_true e₀.2) h.1) d
      rw [mem]
      simp only [Bool.not_false,ite_true,Rain.mark,off,Bool.false_eq_true,ite_false]
      exact idle d
    rw [mem]
    exact idle d
  obtain ⟨free,fixed,plain⟩ := guarded
  have z : (task.pending.map
      (fun u => scalarJob u ((task.pending.map Emergence.program).getD {}).narrow)).getD {} =
      ({} : Orders) := by
    cases e : task.pending <;> rw [e] at plain <;> exact plain
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_other _ _ _ _ _ _ _ _ (by cases d <;> decide)]
  dsimp only [rawIssue]
  simp only [Live.Protection.absent mem]
  change weave y (Live.visible (narrowRow _ _ task.pending) _) _ = _
  unfold task vis at fixed z free ⊢
  simp only [mem,Bool.and_false,Bool.false_eq_true,ite_false,fixed,id_eq,narrowRow,z]
  exact spare _ y d (safePort s y cfg.mode adv free)

#print axioms reserve

end Storage

end
end Gacs.Paper.Frontier.Cradle.Glass

