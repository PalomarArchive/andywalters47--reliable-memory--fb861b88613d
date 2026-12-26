module

public import Gacs.Paper.Frontier.ShelterInboxGoal

/-! Both surviving evaluations have a full thaw margin
before each reader job and enough time to finish it. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading Loading.Adj
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Caller.Field Live.Parity.Height Live.Recover
namespace Record
variable (p : Record e r) {n : ℕ} {y : Fin 3}

theorem bounds (y : Fin 3) (i : ℕ) (on : i < j.s.Q) :
    heightAt j e.x i p.a + 7000 < jobBegin j.s r y ∧
    jobEnd j.s r y < heightAt j e.x i p.b := by
  have size := p.core.size
  have site : p.i < j.s.Q := Nat.lt_of_succ_lt p.core.inner.2
  have a : heightAt j e.x i p.a ≤ heightAt j e.x p.i p.a + j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q)
      (p.run.passage.strip.rows p.a ⟨le_rfl,p.within.2.1.le⟩).2.1 site i on (by omega) (by omega)
  have b : heightAt j e.x p.i p.b ≤ heightAt j e.x i p.b + j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q)
      (p.run.passage.strip.rows p.b ⟨p.within.2.1.le,le_rfl⟩).2.1 on p.i site (by omega) (by omega)
  rw [p.early] at a
  rw [p.late] at b
  constructor
  · unfold jobBegin
    unfold beginRound at a
    dsimp only
    omega
  have span : jobEnd j.s r y + 2*j.s.Q ≤ copyEnd (localVisit j.s 0) r (dataSlot y) := (jobSpan (Ribbon.receiver305 g) j r y).2.2
  have limit : copyEnd (localVisit j.s 0) r (dataSlot y) ≤ sendAge j.s r :=
    (Loading.room (Loading.paid (s:=j.s) 0 p.run.passage.room) r (dataSlot y)).2.2.1
  unfold sendAge Desk.begin at limit
  unfold endRound at b
  unfold Eval.unit at *
  omega

theorem cutAt (on : i < j.s.Q)
    (small : heightAt j e.x i p.a + 7000 < n) (late : n < heightAt j e.x i p.b) :
    p.safe i n := by
  let x := point j e.x i
  let strip := p.run.passage
  have life : MemberRun j.A x p.a p.b := strip.run on
  have lo : heightAt j e.x i p.a < n-1 := by omega
  have hi : n-1 < heightAt j e.x i p.b := by omega
  obtain ⟨q,v,l,m,call,pre,post,_⟩ := sourceAt life
    (Ballot.notCut strip.strip on strip.time) (n-1) 0 (fun _ => ()) (fun _ => ()) (by
      intro f k s change
      obtain ⟨w,act,eq⟩ := PairGrid.active (A:=j.A) f life s change
      exact ⟨w,act,eq,fun _ => (ite_self _).symm⟩) lo hi
  have h : ∃ t, Arrived (Ribbon.receiver305 g) j e.x p.a p.b i n t :=
    ⟨v,⟨(l.trans call.before).le,m⟩,post.trans (by omega),q,l,call,
      (congrArg Nat.succ pre).trans (by omega)⟩
  unfold safe dates Caller.Field.moment
  rw [dite_eq_left h]
  exact h.choose_spec

theorem onTime (on : i < j.s.Q) (low : jobBegin j.s r y ≤ n) (high : n ≤ jobEnd j.s r y) :
    p.safe i n := by
  exact p.cutAt on ((p.bounds y i on).1.trans_le low) (high.trans_lt (p.bounds y i on).2)

end Record

theorem lastPass : PickGoal := by
  intro g j e run init k r
  change alternative k (decide (k = 1)) ≠ k ∧ 0 < (alternative k (decide (k = 1))).val ∧
    ∀ y : Fin 3, y ≠ k → y.val ≤ (alternative k (decide (k = 1))).val
  generalize k = x
  fin_cases x <;> decide

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
