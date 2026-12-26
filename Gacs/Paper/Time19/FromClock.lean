module

public import Gacs.Paper.Time19.LaterPrint

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending WorkBand
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ}
  {lo hi t v w q r z a u : Time} {pivot : ℕ}

theorem clockWork (bank : ClockCopy) : WorkLater := by
  intro clock g j e a h init fresh live tr
  obtain ⟨i,k,t,y,slot,z,copy⟩ := printedBit bank clock g j e a h init fresh live tr
  let b := tr.stretch
  have first := slot.anchor.jump
  rw [zeroPoint] at first
  have middle := slot.first
  have endAt := slot.second
  have low : a ≤ (i:Time) := le_self_add.trans slot.anchor.warm.le
  have warmed : e.u+9*j.s.high ≤ (i:Time) := by
    refine (add_le_add_left tr.short _).trans ?_
    rw [add_assoc,show 2*j.s.high+9*j.s.high = 11*j.s.high by ring]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans
      slot.anchor.warm.le
  have root := atRootCell b ⟨low,slot.anchor.ends⟩
  have seen : gate (installed g) j.n e.x j.w i := ⟨root.1,root.2,slot.date,slot.reload⟩
  let date := i + delay (installed g).plan j.n
  have kt : k < t := endAt.1
  have ik : (i:Time) < k := middle.1
  have top : (t:Time) ≤ h := slot.read.1.le.trans slot.stop
  have dk : k ∈ Set.Icc a h := ⟨low.trans ik.le,kt.le.trans top⟩
  have dt : (t:Time) ∈ Set.Icc a h := ⟨dk.1.trans kt.le,top⟩
  have on : 0 < j.s.Q := by have := (stages j.s).1;omega
  have safe (v : Time) (d : v ∈ Set.Icc a h) : Fourteen.guard j.M j.h e.x v true := by
    have l := b.strip.safe _ on v d
    rw [rootLoc] at l
    exact l
  have present (v : Time) (d : v ∈ Set.Icc a h) := rootExists b d
  have hold : (i:Time)+j.s.low ≤ k := Fourteen.lower j.ground.tests first middle
    (present _ ⟨low,ik.le.trans dk.2⟩) (own_guard _ (safe k dk))
  have within : (date:Time) < k := by
    rw [show (date:Time) = i + (delay (installed g).plan j.n:Time) from Nat.cast_add _ _]
    exact (add_lt_add_right (lagFits (installed g).plan j.n) _).trans_le hold
  have delayDate : (i:Time) ≤ date := Nat.cast_le.mpr (Nat.le_add_right _ _)
  have paid : e.u+9*j.s.high ≤ date := warmed.trans delayDate
  have started : e.a ≤ e.u := (Twenty.first j.r j.h e.event).1
  have early : e.a+9*j.s.high ≤ date := (add_le_add_left started _).trans paid
  have pos : 0 < (date:Time) := by
    have hpos : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
    exact ((show 0 < 9*j.s.high by positivity).trans_le le_add_self).trans_le early
  have before : (date:Time) ≤ e.a+2*j.s.next.high :=
    within.le.trans (dk.2.trans (tr.until.trans e.event.2.2.2))
  have one : k ≤ i + j.s.high := Fourteen.upper j.ground.tests middle
    (present _ ⟨low,ik.le.trans dk.2⟩) (arm_self _ (safe k dk)) j.ground.regular.right
  have two : (t:Time) ≤ k+j.s.high := Fourteen.upper j.ground.tests endAt
    (present k dk) (arm_self _ (safe t dt)) j.ground.regular.right
  have bound : (t:Time) ≤ date+2*j.s.high := by
    rw [two_mul,←add_assoc]
    exact two.trans (add_le_add_left (one.trans (add_le_add_left delayDate _)) _)
  refine ⟨i,⟨⟨early,before⟩,?_,low,fun l lower upper =>
    present l ⟨lower,(Nat.cast_le.mpr upper).trans (ik.le.trans dk.2)⟩,
    seen,fun l lo lt bad => (firstPulse b slot.anchor lo (Nat.cast_lt.mpr lt)).ne bad.2.2.1⟩,
    k,t,z,⟨?_,present k dk,endAt,bound⟩,present t dt,copy⟩
  · exact paid
  rw [ite_eq_right (fun a => pos.ne' a.1)]
  exact ⟨within,middle.2.1,fun v hv => middle.2.2 v (delayDate.trans_lt hv)⟩

theorem fromClock (bank : ClockCopy) : FromClock := by
  intro clock dispatch seed g m n x a
  dsimp only
  intro w allowed u v guard
  let j : Stage (installed g) g.val := ⟨m,n,w,allowed.1,allowed.2.1⟩
  have snap := Twenty.snapshot j.r j.h j.gridline (fromBirth seed g m n x a w allowed)
    (x:=x) (a:=a) (u:=u) (v:=v) (j:=false) guard.1 guard.2.1
  let e : j.Task := ⟨x,a,u,v,guard.1,guard.2.1,snap⟩
  have fresh : Fresh g e := allowed.2.2.1
  have live : Occupied g e := guard.2.2
  have birth := seed g j
  have run : ∃ lo hi, Trail g e lo hi := by
    by_cases hit : EarlyHit g e
    · obtain ⟨h,p⟩ := repair dispatch g j e birth fresh live hit
      exact ⟨_,h,.inr ⟨rfl,hit,p⟩⟩
    obtain ⟨_,_,_,h,p⟩ := dryStrip g j e birth fresh live hit
    exact ⟨_,h,.inl ⟨rfl,hit,p⟩⟩
  obtain ⟨lo,hi,tr⟩ := run
  obtain ⟨i,ready,paid⟩ := clockWork bank clock g j e lo hi birth fresh live tr
  have atI : (patient g m n x a).when w = (i+delay (installed g).plan j.n:ℕ) :=
    patientChoice g j e lo hi i birth live tr ready
  rw [atI]
  exact paid

theorem clockTarget (bank : ClockCopy) (clock : GClock) (run : Dispatch) (seed : Seeded) :
    Target := ⟨patient,patientDated,patientCausal,fromClock bank clock run seed⟩



theorem actualLater (bank : ClockCopy) : ActualLater := clockTarget bank

end
end Gacs.Paper.Frontier.Time19
