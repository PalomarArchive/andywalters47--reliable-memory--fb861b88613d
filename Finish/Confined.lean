module

public import Finish.Once
public import Finish.Kept
public import Finish.Calm
public import Finish.Agree
public import Gacs.Paper.Frontier.WorkBandChoice

/-! CLAUDE_1, 23 December 2026. §§17.2, 19.12, 20.2. If the output keeps the colony, no column that lives from the
opening capture carries a mark after its decision, up to one half read after the last candidate. So marks can stand
only in columns that the strike emptied. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Shelter
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Caller.Field Live.Access Template
open Cradle.Glass Cradle.Glass.Thrust
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task} {k : ℕ} {w z T : Time}

/-- An output that keeps the colony gives no mark. -/
theorem kept_vote (v : Slice) (occupied : (arg g e v).center.2.1.kind ≠ .vac)
    (keeps : (Shelter.Any.issuedBy (g:=g) (arg g e v)).kind ≠ .vac) :
    (Eval.marked (j.U.Tr (arg g e v)).1).doomed = false := by
  let a := Ribbon.receiver305 g
  have same : issued a j (arg g e v) = (j.U.Tr (arg g e v)).1 := WorkBand.Finish.issuedExact a j (Shelter.proper g e v)
  have vote := WorkBand.vote_issued a j (arg g e v)
  have keep : (issued a j (arg g e v)).kind ≠ .vac := keeps
  have off := vote.trans (decide_eq_false fun h => h.elim occupied keep)
  exact (congrArg (fun q => !Control.retainVote q) same).symm.trans off

/-- At a decision before the summit every pass has begun. -/
theorem pass_begun {r : Fin 3} {q : Duet.Any.Record (completed e).window r}
    (s : Six.Schedule (completed e).window) (hq : Duet.Any.fitsSix (completed e).window s r q)
    (first : members j.r j.h e.x e.u) (on : k < j.s.Q) (life : MemberRun j.A (point j e.x k) e.u w)
    (now : heightAt j e.x k w = j.s.process) (top : w < s.summit) : q.a ≤ w := by
  by_contra! early
  have up := s.above
  have room := q.run.passage.room
  have pivot : s.pivot < j.s.Q := Nat.lt_of_succ_lt up.core.inner.2
  rw [hq.2.1] at early
  have low := (s.compute r).left.earlier w life.first early
  obtain ⟨c,uc,cw,short,row⟩ := up.base_row first (t:=w) ⟨life.first,top.le⟩
  have near : heightAt j e.x k c ≤ heightAt j e.x s.pivot c+j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q) row.2.1 pivot _ on (by omega) (by omega)
  have high : heightAt j e.x s.pivot c+5*j.s.Q < j.s.U := up.top row uc (cw.trans_lt top) pivot
  have dp := j.stored_drift (up.life.during uc cw top.le) short (A:=heightAt j e.x s.pivot c)
    (B:=heightAt j e.x s.pivot w) rfl rfl
  have dk := j.stored_drift (life.during uc cw le_rfl) short (A:=heightAt j e.x k c)
    (B:=heightAt j e.x k w) rfl rfl
  have kc : heightAt j e.x k c < j.s.U := (stateRow j.r j.h e.x c k).age.isLt
  have size := up.core.size
  have order := WorkBand.interval j.s r room
  have last := (roundRange j.s r room).2.2
  have grow : j.s.process+13*j.s.Q ≤ j.s.U := by
    have := stages j.s
    unfold Level.U Level.stop; omega
  change heightAt j e.x s.pivot w < beginRound j.s r at low
  unfold beginRound at low
  unfold endRound at last
  unfold Eval.unit at *
  omega

/-- **Confinement.** A column alive from the opening capture has no mark after its decision. -/
theorem confined (init : j.startBirth) (hit : e.oneIsland) (run : GTargets.actual) (o : Bool)
    (keeps : (Shelter.Any.issuedBy (g:=g) (arg g e (select e run init (Shelter.picked e run init o)))).kind ≠ .vac)
    (H : Thrust.Between j e.x e.a z e.u z) (zv : z ≤ e.v) (first : captures j.r j.h e.x e.u) (on : k < j.s.Q)
    (life : MemberRun j.A (point j e.x k) e.u T) (near : T ≤ z+halfRead j.s) :
    ∀ w ∈ Set.Icc e.u T, heightAt j e.x k w = j.s.process →
      (j.data (point j e.x k) w).result.doomed = false := by
  intro w hw now
  let s := itinerary e run init
  have row := first.2.1.now.1
  have cut := life.during le_rfl hw.1 hw.2
  have top : w < s.summit := one_decision init hit s H zv row on cut now (hw.2.trans near)
  let A := Ribbon.receiver305 g
  obtain ⟨i,mid,clean,_⟩ := open_columns (j:=j) (A.scale : Parity.Height.Scale j.s.plan _)
    A.margins.smallGap (Recover.packed j.s A.scale A.width) (completed e).window
  have c := Cradle.Glass.Soundings.Cove.Upto.of_life (s:=s) (i:=i) ⟨mid,clean⟩ row on cut top
    (fun hq => pass_begun s hq row on cut now top)
  obtain ⟨r,q,h⟩ := Cradle.Glass.Soundings.Cove.voices (chosen_fits e run init o)
    (Cradle.Glass.Soundings.Cove.onFlag s)
  have got := c.voted h (Cradle.Glass.Soundings.Cove.onWriter s) now.ge
  rw [chosen_arg e run init o] at got
  change (j.cell (j.h (point j e.x k) w)).2.result.doomed = false
  have eq := congrArg (fun d => d.doomed) got
  refine Eq.trans eq (kept_vote _ ?_ keeps)
  rw [arg_center g e init, ← e.before.2.2]
  exact e.event.2.1

/-- After the decision there is no mark. -/
theorem confined_bare (init : j.startBirth) (hit : e.oneIsland) (run : GTargets.actual) (o : Bool)
    (keeps : (Shelter.Any.issuedBy (g:=g) (arg g e (select e run init (Shelter.picked e run init o)))).kind ≠ .vac)
    (H : Thrust.Between j e.x e.a z e.u z) (zv : z ≤ e.v) (first : captures j.r j.h e.x e.u) (on : k < j.s.Q)
    (life : MemberRun j.A (point j e.x k) e.u T) (near : T ≤ z+halfRead j.s)
    (old : j.s.process < heightAt j e.x k T) : (j.data (point j e.x k) T).core.val.doomed = false := by
  refine j.unmarked_after life ?_ (confined init hit run o keeps H zv first on life near) old
  have core : Core j.s (j.s.Q/2) := by
    have size := (itinerary e run init).above.core.size
    exact ⟨size,by omega,by omega⟩
  have low := core.young first.2.1.now.1 first.2.1.now.2
  have dist : heightAt j e.x k e.u ≤ heightAt j e.x (j.s.Q/2) e.u+j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q) first.2.1.now.1.2.1 (by omega) _ on (by omega) (by omega)
  have big := compute j.s (size_ok g j)
  have order := (WorkBand.interval j.s 0 (size_ok g j))
  change heightAt j e.x (j.s.Q/2) e.u+4223 ≤ j.s.Q at low
  change heightAt j e.x k e.u ≤ j.s.process
  omega

/-- Once unmarked it stays so, over the turnover too. -/
theorem confined_calm (init : j.startBirth) (hit : e.oneIsland) (run : GTargets.actual) (o : Bool)
    (keeps : (Shelter.Any.issuedBy (g:=g) (arg g e (select e run init (Shelter.picked e run init o)))).kind ≠ .vac)
    (H : Thrust.Between j e.x e.a z e.u z) (zv : z ≤ e.v) (first : captures j.r j.h e.x e.u) (on : k < j.s.Q)
    (life : MemberRun j.A (point j e.x k) e.u T) (near : T ≤ z+halfRead j.s) (date : w ∈ Set.Icc e.u T)
    (old : j.s.process < heightAt j e.x k w) : (j.data (point j e.x k) T).core.val.doomed = false :=
  j.stays_unmarked (life.during date.1 date.2 le_rfl)
    (confined_bare init hit run o keeps H zv first on (life.during le_rfl date.1 date.2) (date.2.trans near) old)
    (fun t h => confined init hit run o keeps H zv first on life near t ⟨date.1.trans h.1,h.2⟩)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.confined
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.confined_calm
