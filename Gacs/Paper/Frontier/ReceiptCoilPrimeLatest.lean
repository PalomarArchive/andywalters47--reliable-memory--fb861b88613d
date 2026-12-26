module

public import Gacs.Paper.Frontier.ReceiptCoilPrimeSweep

/-! §18.4. Locate the latest true ignition even in the very first two dwells and bound a nonfinal acknowledgment. -/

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
variable (a : Sender A axis takeAt lo hi d q book) (old : NoCarry A axis takeAt lo hi d q)
include a old

theorem Sender.latestStart (first : lo ≤ z) (free : L z (q-1)=none)
    (span : z ≤ t) (last : t ≤ hi) (seen : L t (q-1) = some p)
    (grid : discrete A.h) (unit : 1 ≤ H) :
    ∃ x ∈ Set.Icc z t, ∃ w ∈ Set.Ioc x t, L x (q-1) = none ∧
      Lit A axis takeAt lo x (q-1) w ∧ (∀ y ∈ Set.Ico x w, L y (q-1)=none) ∧
      (∀ y ∈ Set.Icc w t, L y (q-1) ≠ none) ∧ w ≤ x+H := by
  let P := fun u => ∀ x ∈ Set.Icc u t, L x (q-1) ≠ none
  have earlier : ¬ P z := fun e => e z ⟨le_rfl,span⟩ free
  have now : P t := by
    rintro x ⟨low,high⟩
    rw [high.antisymm low,seen]
    simp
  have eq {x y : Time} (h : ⌊x⌋₊=⌊y⌋₊) : L x (q-1)=L y (q-1) :=
    congrArg (takeAt (q-1)) ((grid _ _).trans ((congrArg
      (fun n : ℕ => A.h (axis (q-1)) n) h).trans (grid _ _).symm))
  have steady (x y) (_ : z ≤ x) (_ : x ≤ y) (yt : y ≤ t) (same : ⌊x⌋₊=⌊y⌋₊)
      (lit : P y) : P x := by
    intro v d
    rcases le_total y v with late|before
    · exact lit v ⟨late,d.2⟩
    rw [eq ((Nat.floor_mono before).antisymm (same.ge.trans (Nat.floor_mono d.1)))]
    exact lit y ⟨le_rfl,yt⟩
  obtain ⟨x,w,early,step,before,hits,quiet⟩ := Stage.FinishSpan.entry earlier now span steady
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
  have lit := a.firstLight old (first.trans early) off step.1 (before.trans last)
    (hits w ⟨le_rfl,before⟩)
  have edge : w ≤ x+H := by
    by_contra! tooLong
    have cut := step.2 (x+1) ⟨le_self_add,(add_le_add_right unit _).trans_lt tooLong⟩
    rw [Nat.floor_add_one zero_le] at cut
    omega
  exact ⟨x,⟨early,step.1.le.trans before⟩,w,⟨step.1,before⟩,off,lit,standby,hits,edge⟩

theorem Sender.firstBrief (first : lo ≤ z) (free : L z (q-1)=none)
    (lit : Lit A axis takeAt lo z (q-1) w)
    (standby : ∀ x ∈ Set.Ico z w, L x (q-1)=none)
    (busy : ∀ x ∈ Set.Icc w t, L x (q-1)≠none)
    (seen : L t (q-1) = some p) (different : p.home ≠ d)
    (rear : L t (q-1-1) = none) (last : t ≤ hi) :
    t < w+4*(q.toNat:Time)*H := by
  by_contra! long
  have zle := first
  have zw : z < w := by obtain ⟨_,_,_,_,s,_⟩ := lit;exact s.1.trans_le s.2
  have width := a.span (zle.trans (zw.le.trans (le_self_add.trans (long.trans last))))
  have cost : propBy q d w H + (q.toNat:Time)*(2*H) ≤ t := by
    have dim : (q-1-d).toNat ≤ q.toNat := by omega
    refine le_trans ?_ long
    calc
      _ ≤ w+(q.toNat:Time)*(2*H)+(q.toNat:Time)*(2*H) := by unfold propBy;gcongr
      _ = _ := by ring
  obtain ⟨u,v,b,low,date,post⟩ :=
    a.firstAwake old (i:=d) le_rfl (by omega) first free lit (le_self_add.trans (cost.trans last))
  have till := date.2.trans (le_self_add.trans cost)
  have home := post.home
  have since := zle.trans date.1.le
  have after : w ≤ v := by
    by_contra! tooSoon
    have silent := (a.log.data v ⟨since,till.trans last⟩).chart.clean le_rfl
      (by omega) (standby _ ⟨date.1.le,tooSoon⟩)
    exact Option.some_ne_none _ (post.mark.symm.trans silent)
  obtain ⟨wave,clear⟩ := a.firstPulse old low post (till.trans last)
  have absent : ¬hit A axis takeAt q book b v t (q-1) := by
    rintro ⟨x,dates,switchAt,there,_⟩
    have same := a.stuck home (since.trans dates.1) switchAt there dates.2 last
      (fun y l r => busy y ⟨after.trans (dates.1.trans l),r⟩)
    exact different ((congrArg Token.home (Option.some.inj (seen.symm.trans same))).trans home)
  apply wave.rear clear (by omega) absent last _ rear
  intro miss
  refine wave.press clear (by omega) (by omega) miss ?_ last
  have dim : wind (q-1-1) b ≤ q.toNat := by unfold wind;omega
  exact (add_le_add date.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr dim) zero_le)).trans cost

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
