module

public import Onset22.Strip

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Onset
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Stage.Doom

open Shoulder (Pick)
open Spine.Passage.Chain



open Pace (threshold Reading Account block)

/-- The assignment supplies the wide parameter via the actual receiver. -/
theorem capacity (j : MachineStage g) :
    10000000000000000000000000*j.s.Q ≤ Wake.scale j.s := by
  have high : 10000000000000000000000000 ≤ j.s.plan.R :=
    (by decide : 10000000000000000000000000 ≤ Lift21.wideEnough).trans (Ribbon.receiver305 g).margins.smallGap
  have p : 0 < j.s.next.P := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
  exact Nat.mul_le_mul_right _ (high.trans (Nat.le_mul_of_pos_right _ p))

theorem delayed (lo : b ≤ s)
    (fee : (Wake.scale j.s:Time)*j.s.high ≤ 12000*halfRead j.s + 200000*(s-b)) :
    b+10000000000000000*halfRead j.s ≤ s := by
  have credit := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (capacity j))
    (show 0 ≤ j.s.high from zero_le)
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at credit
  change 10000000000000000000000000*halfRead j.s ≤ _ at credit
  have add := tsub_add_cancel_of_le lo
  have big := Span.wide j
  have pos := Damage.positive j.s
  rify at credit fee add big pos ⊢
  linarith only [credit,fee,add,big,pos]

theorem rollback {U α β m : ℕ} (mono : α ≤ β) (cost : β ≤ α+1000000)
    (hot : m+(n+1)*1000000 ≤ min β (U-β)) :
    m+n*1000000 ≤ min α (U-α) := by
  rw [Nat.succ_mul, ←Nat.add_assoc] at hot
  obtain ⟨lo,hi⟩ := le_min_iff.mp hot
  exact le_min (Nat.le_of_add_le_add_right (lo.trans cost))
    ((Nat.le_add_right _ _).trans (hi.trans (Nat.sub_le_sub_left mono _)))

/-- Step back in paid blocks, clipping to a on the final step. -/
theorem earlier (bill : Account j o x b t) (after : b ≤ a)
    (now : belonging j.A o x s) (before : a ≤ s) (done : s ≤ t)
    (short : s ≤ a+(n:Time)*block j)
    (hot : threshold j.s+j.s.Q+n*1000000 ≤ Phase.phase j x s) :
    threshold j.s+j.s.Q ≤ Phase.phase j x a := by
  induction n generalizing s with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at short
    rw [le_antisymm before short]
    omega
  | succ n ih =>
    have seen : Reading j o x b t s := ⟨after.trans before,done,now,by omega⟩
    obtain ⟨first,rate⟩ := bill.pay s seen
    obtain ⟨r,date⟩ := exists_add_of_le (le_add_self.trans first)
    rw [add_comm] at date
    let l := max a r
    have ls : l ≤ s := max_le before (le_self_add.trans date.ge)
    have la : a ≤ l := le_max_left _ _
    have sl : s ≤ l+block j := date.le.trans (add_le_add_left (le_max_right _ _) _)
    obtain ⟨mem,_,mono,cost⟩ := rate l s ls done sl le_self_add sl
    refine ih mem la (ls.trans done) ?_ ?_
    · rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at short
      exact max_le le_self_add (le_of_add_le_add_right (date.ge.trans short))
    change _ ≤ min (posAge j x s) (j.s.U-posAge j x s) at hot
    change _ ≤ min (posAge j x l) (j.s.U-posAge j x l)
    exact rollback mono cost hot

theorem peak_from (row : cohort j.r j.h o a)
    (site : i < j.s.Q) (hot : threshold j.s+j.s.Q ≤ Phase.phase j (pitch j o i) a) :
    peak j o a := by
  intro k inside
  have on := (bulk inside).site
  refine ⟨Sprout.stamped row on,?_⟩
  by_contra! cold
  change threshold j.s+j.s.Q ≤ min (stateRow j.r j.h o a i).age.val
    (j.s.U-(stateRow j.r j.h o a i).age.val) at hot
  change min (stateRow j.r j.h o a k).age.val
    (j.s.U-(stateRow j.r j.h o a k).age.val) < threshold j.s at cold
  let h := threshold j.s-1
  have edge : Stage.edgeAge (s:=j.s) h (stateRow j.r j.h o a k).age := by
    unfold Stage.edgeAge h
    omega
  have next := Debit.onRow (s:=j.s) (n:=j.s.Q) row.1 on site edge (by omega) (by omega)
  unfold Stage.edgeAge at next
  unfold h at next
  omega

theorem Strip.high (f : Strip j e b z q) (stock : q ≤ b+7000*halfRead j.s)
    (bill : Account j e.x (pitch j e.x i) b e.v) (site : i < j.s.Q)
    (span : b+10000000000000000*halfRead j.s ≤ s) (done : s ≤ e.v)
    (now : belonging j.A e.x (pitch j e.x i) s)
    (hot : Wake.scale j.s ≤ 4*Phase.phase j (pitch j e.x i) s) :
    ∃ a, start j q+1 ≤ a ∧ a ≤ e.v ∧ peak j e.x a := by
  have size := Span.wide j
  have one := Shoulder.unit j
  have pos := Damage.positive j.s
  have budget : start j q+1+2*BreakCost j.s ≤ s := by
    unfold start
    rw [Span.cost_eq]
    rify at span stock size one pos ⊢
    linarith only [span,stock,size,one,pos]
  obtain ⟨w,date⟩ := exists_add_of_le (le_add_self.trans budget)
  rw [add_comm] at date
  have early : start j q+1 ≤ w := le_of_add_le_add_right (budget.trans date.le)
  have qw : q+1 ≤ w := le_self_add.trans (le_self_add.trans early)
  obtain ⟨W,lo,hi,_,a,lower,upper,row⟩ := Span.launch f.init f.clear (f.warm.trans qw)
    (fun _ range => f.spent _ ⟨qw.trans range.1,range.2⟩) (Strip.now e) (date.ge.trans done)
  have wa : w ≤ a := le_self_add.trans (lo.trans (le_self_add.trans lower))
  have past := early.trans wa
  have base : b ≤ a := f.from_owner.trans (le_self_add.trans past)
  have fee := Break.reserve j
  have finish : a ≤ s := by
    rify at fee pos upper hi date ⊢
    linarith only [fee,pos,upper,hi,date]
  refine ⟨a,past,finish.trans done,peak_from (row a ⟨le_rfl,le_self_add⟩) site ?_⟩
  apply earlier (n:=20000000000000*j.s.Q) bill base now finish done
  · have left := date.le.trans (add_le_add_left wa _)
    refine left.trans (add_le_add_right ?_ _)
    rw [Span.cost_eq,Nat.cast_mul,Nat.cast_ofNat]
    unfold Pace.block halfRead
    have credit : 0 ≤ (j.s.Q:Time)*j.s.high := zero_le
    rify at credit ⊢
    linarith only [credit]
  have cap := capacity j
  unfold Pace.threshold
  omega

end
end Gacs.Paper.Frontier.Cradle.Glass.Onset
