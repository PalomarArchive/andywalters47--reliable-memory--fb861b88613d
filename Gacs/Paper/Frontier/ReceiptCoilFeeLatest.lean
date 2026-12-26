module

public import Gacs.Paper.Frontier.ReceiptCoilFeeFront

/-! §18.4. Work backward to the last empty interval at the head of a current sweep, on the same projected row as the guard read. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Live.Mail Live.Mail.Drain
namespace Coil
open ClearLine Spool.Mark
set_option maxRecDepth 3200
set_option maxHeartbeats 600000
variable {s : Level} {S D : Type} {A : Scene s S D} {lo hi u v t w z : Time}
  {axis : ℤ → ℤ} {takeAt : ℤ → S → Option Token} {p b m : Token}
  {d q i y : ℤ} {book : Time → Sheet}
local notation "L" => lane A axis takeAt
local notation "H" => A.M.P.upper
variable (a : Sender A axis takeAt lo hi d q book)

theorem Chart.startShape {i : ℤ} {x : Lane} {m : ℤ → Mark}
    (old : Chart d q x m) (first : x (q-1)=none)
    (left : d ≤ i) (right : i<q) : m i = hollow i := by
  have pos := old.start
  rcases (show i≤q-1 by omega).eq_or_lt with eq|less
  · subst i
    have on : inside d q (q-1) := ⟨by omega,by omega⟩
    obtain ⟨v,hole⟩ := old.empty on first
    have spot := old.valid on
    rw [hole] at spot
    rw [hole,spot.2.2.2 (by omega)]
  exact old.clearRear left (by omega) (Chart.startShape (i:=i+1) old first (by omega) (by omega))
termination_by (q-1-i).toNat
decreasing_by omega

include a

theorem Sender.initiated (first : lo+2*H ≤ z) (free : L z (q-1)=none)
    (after : z < w) (last : w ≤ hi) (lit : L w (q-1) ≠ none) :
    BirthBy A axis takeAt lo z (q-1) w := by
  have low := le_self_add.trans first
  have width := a.span (low.trans (after.le.trans last))
  have run := a.run (q-1) (by omega) (by omega)
  obtain ⟨u,v,zv,vw,pay,call,off,has,sw,_⟩ :=
    broke run (ack:=fun x => takeAt (q-1) x ≠ none) low (not_not.mpr free)
      after.le last lit
  rw [two_mul,←add_assoc] at first
  have left := (lt_of_add_lt_add_right (first.trans_lt pay)).le
  have stop := vw.trans last
  have prior := le_self_add.trans left
  have openAt : L u (q-1) = none := not_not.mp off
  have old := (a.log.data u ⟨prior,call.before.le.trans stop⟩).chart
  have act := a.step (q-1) (by omega) (by omega) u v prior stop call
  rcases act.choice with move|⟨_,_,p,hit,home⟩|rest
  · have empty := old.clean (i:=q-1-1) (by omega) (by omega) openAt
    apply False.elim;apply has
    change L v (q-1) = none
    rw [move];simp [coast,openAt,empty]
  · exact ⟨u,v,p,left,pay,⟨zv,vw⟩,home,call,sw,openAt,hit⟩
  exact False.elim (rest.old openAt)

theorem Sender.startOld (first : lo+2*H ≤ z) (free : L z (q-1)=none)
    (span : z ≤ t) (last : t ≤ hi) (seen : L t (q-1) = some p)
    (different : p.home ≠ d) (rear : L t (q-1-1)=none)
    (grid : discrete A.h) (unit : 1 ≤ H) :
    ∃ y ∈ Set.Icc z t, L y (q-1) = none ∧ t < (y+H) +4*(q.toNat:Time)*H := by
  let P := fun u => ∀ x ∈ Set.Icc u t, L x (q-1) ≠ none
  have earlier : ¬ P z := fun e => e z ⟨le_rfl,span⟩ free
  have now : P t := by
    rintro x ⟨low,high⟩
    rw [high.antisymm low,seen]
    simp
  have eq {x y : Time} (h : ⌊x⌋₊=⌊y⌋₊) : L x (q-1)=L y (q-1) :=
    congrArg (takeAt (q-1)) ((grid _ _).trans ((congrArg
      (fun n : ℕ => A.h (axis (q-1)) n) h).trans (grid _ _).symm))
  have old (x y) (_ : z ≤ x) (_ : x ≤ y) (yt : y ≤ t) (same : ⌊x⌋₊=⌊y⌋₊)
      (lit : P y) : P x := by
    intro v d
    rcases le_total y v with late|before
    · exact lit v ⟨late,d.2⟩
    rw [eq ((Nat.floor_mono before).antisymm (same.ge.trans (Nat.floor_mono d.1)))]
    exact lit y ⟨le_rfl,yt⟩
  obtain ⟨x,w,early,step,before,hits,quiet⟩ := Stage.FinishSpan.entry earlier now span old
  have standby (v : Time) (time : v ∈ Set.Ico x w) : L v (q-1) = none := by
    rw [eq (step.2 v time)]
    by_contra on
    apply quiet x ⟨early,step.1⟩
    intro s date
    rcases le_or_gt w s with late|past
    · exact hits s ⟨late,date.2⟩
    rw [eq (step.2 s ⟨date.1,past⟩)]
    exact on
  have off := standby x ⟨le_rfl,step.1⟩
  have lit := a.initiated (first.trans early) off step.1 (before.trans last) (hits w ⟨le_rfl,before⟩)
  have quick := a.brief (first.trans early) off lit standby hits seen different rear last
  have edge : w ≤ x+H := by
    by_contra! tooLong
    have cut := step.2 (x+1) ⟨le_self_add,(add_le_add_right unit _).trans_lt tooLong⟩
    rw [Nat.floor_add_one zero_le] at cut
    omega
  exact ⟨x,⟨early,step.1.le.trans before⟩,off,quick.trans_le (add_le_add_left edge _)⟩


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


