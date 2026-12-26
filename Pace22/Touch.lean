module

public import Pace22.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Phase
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage

variable {g : Goal} {j : MachineStage g} {o x y X : ℤ} {a b t v u h r l z c : Time}
    {i m n k q D : ℕ} {e : j.New}

namespace TouchStrip
open Impact Spine Stage.RecoveryWindow Spread
variable {w s p : Time}

def paidSpan (j : MachineStage g) (o : ℤ) (i : ℕ) (s t : Time) :=
  ∀ k, Stage.around i 200 k → ∀ z, s ≤ z+4200000000*j.s.high → z ≤ s+4200000000*j.s.high →
    z ≤ t → belonging j.A o (pitch j o k) z → j.PaidExit (pitch j o k) z

def floorAt (j : MachineStage g) (a : Time) :=
  a+3000*(j.s.Q:Time)*j.s.high+10*j.s.high

theorem near (j : MachineStage g) (o : ℤ) (loc : Stage.around i 600 k) :
    Near j.s (pitch j o i) (pitch j o k) 700 := by
  refine ⟨(k:ℤ)-i,?_,?_⟩
  · unfold Stage.around at loc; rw [abs_le]; constructor <;> omega
  · simp only [pitch,Nineteen.place];ring

variable (ed : Edition (g:=g) j o i a w t)
include ed

theorem strips (loc : Stage.around i 300 k) :
    Slices j.A o (pitch j o k) true (floorAt j a) t := by
  intro u x start length stop short
  have au : a ≤ u := le_self_add.trans (le_self_add.trans start)
  have center := ed.right
  have mid := center
  unfold Twelve.center at mid
  unfold Stage.around at loc
  have take (l : ℕ) (lim : l ≤ 120) :=
    ed.stretch.sc _ (near j o (k:=k+l) (by unfold Stage.around;omega))
  have same (l : ℕ) : (Seventeen.Locus.ray j.s (pitch j o k) true).place l = pitch j o (k+l) :=
    straight j o k l
  have geo : sector j.s o (pitch j o k) true := ⟨k,rfl,⟨by omega,by omega⟩,by simp only [ite_true]; omega⟩
  refine ⟨geo,length,short,?_,?_,?_⟩
  · intro l lim; rw [same]; exact sectionOf (take l lim).1 au stop
  · intro l lim; rw [same]; exact fun z hz => (take l lim).2.1 z ⟨au.trans hz.1,hz.2.trans stop⟩
  intro l lim z date
  rw [same]
  exact ed.threshold _ (near j o (by unfold Stage.around;omega)) _
    ((le_self_add.trans start).trans (le_self_add.trans date.1)) (date.2.trans stop)

theorem later (loc : Stage.around i 300 k) (start : floorAt j a ≤ v) (done : v ≤ t) :
    ∃ p ≤ t, v ≤ p ∧ p ≤ v+4000000000*j.s.high ∧ belonging j.A o (pitch j o k) p := by
  have mid := ed.right
  unfold Twelve.center at mid
  have ok : k < j.s.Q := by unfold Stage.around at loc;omega
  have yes := Sprout.stamped ed.row ok
  rcases le_total t (v+4000000000*j.s.high) with h|h
  · exact ⟨t,le_rfl,done,h,yes⟩
  obtain ⟨u,l,r,mem⟩ := Slices.earlier (strips ed loc) (j.slice_bound (Sprout.funds j)) yes start h
  exact ⟨u,r.trans h,l.le,r,mem⟩

theorem front (loc : Stage.around i 300 k) (start : floorAt j a ≤ u) (stop : p ≤ t) :
    FrontTests j.A (pitch j o k) u p := by
  have au : a+10*j.s.high ≤ u := by
    apply le_trans _ start
    exact add_le_add_left le_self_add _
  have warm : 3*j.s.high ≤ u :=
    (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 10) zero_le).trans (le_add_self.trans au)
  refine ⟨warm,?_⟩
  intro x l v early late
  change u < v+3*j.s.high at early
  have past : a ≤ v := by
    have pos := Damage.positive j.s
    rify at early au pos ⊢;linarith only [early,au,pos]
  have nearX : ∃ n, Stage.around i 600 n ∧ x = pitch j o n := by
    have left := ed.left
    unfold Stage.around at loc ⊢
    rcases l with rfl|⟨d,rfl⟩
    · exact ⟨_,by omega,rfl⟩
    cases d
    · refine ⟨k-1,by omega,?_⟩
      change pitch j o k - (j.s.B:ℤ) = _
      simp only [pitch,Nineteen.place,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one];ring
    refine ⟨k+1,by omega,?_⟩
    change pitch j o k + (j.s.B:ℤ) = _
    simp only [pitch,Nineteen.place,Nat.cast_add,Nat.cast_one];ring
  obtain ⟨n,close,rfl⟩ := nearX
  exact (ed.stretch.sc _ (near j o close)).2.1 v ⟨past,late.trans stop⟩ v le_rfl
    (lt_add_of_pos_right _ (Damage.positive j.s))

theorem actual (floor : floorAt j a+20000000000*j.s.high ≤ s)
    (hot : paidSpan j o i s t)
    (early : s ≤ v+132000000*j.s.high) (late : v ≤ s+131000000*j.s.high)
    (done : v ≤ t) (loc : Stage.around i 64 m) :
    belonging j.A o (pitch j o m) v ∧ j.contact (pitch j o m) true v := by
  have pos := Damage.positive j.s
  have room : floorAt j a + 3320000000*j.s.high ≤ v := by
    rify at floor early pos ⊢;linarith only [floor,early,pos]
  have av := le_self_add.trans room
  obtain ⟨d,eq⟩ := exists_add_of_le room
  let c := floorAt j a + d
  have cut : c+3320000000*j.s.high = v := by unfold c;rw [add_right_comm _ d,←eq]
  have start : floorAt j a ≤ c := le_self_add
  have cv : c ≤ v := le_self_add.trans cut.le
  have zone (k : ℕ) (left : i ≤ k+110) (right : k ≤ i+64) (p : Time)
      (stop : p ≤ t) (vp : v ≤ p) (short : p ≤ v+4000000000*j.s.high) :
      Spine.Zone (g:=g) j o (pitch j o k) true c p := by
    have span : p ≤ c+11000000000*j.s.high := by
      apply short.trans
      rw [←cut,add_assoc,←add_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    refine ⟨strips ed (by unfold Stage.around; omega) start (cv.trans vp) stop span,?_,?_⟩
    · intro l lim;rw [straight];exact front ed (by unfold Stage.around;omega) start stop
    intro l lim z date
    rw [straight]
    have zc := date.1
    have zp := date.2
    apply hot _ (by unfold Stage.around;omega) z _ _ (zp.trans stop)
    · rify at cut pos early zc ⊢;linarith only [cut,pos,early,zc]
    · rify at pos short late zp ⊢;linarith only [pos,short,late,zp]
  have i0 := ed.left
  unfold Stage.around at loc
  obtain ⟨p,stop,vp,short,present⟩ := later ed (k:=i-110) (by unfold Stage.around;omega) av done
  have stand := zone (i-110) (by omega) (by omega) p stop vp short
  have warm : beginRim j.s c ≤ v :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 3320000000) zero_le) _).trans cut.le
  have mem : belonging j.A o (Spine.site j (pitch j o (i-110)) true 0) p := by
    rw [straight,Nat.add_zero];exact present
  obtain ⟨n,proof⟩ := stand.tests.classify (j.protocol (Sprout.funds j)) j.clearClock j.orders
    (i:=0) (by decide) ((geared j.s c).trans_le (warm.trans vp)) le_rfl mem
  have cnt : n ≤ 43 := proof.limited
  obtain ⟨l,_,endAt,there⟩ := alongLine stand.tests stand.safe proof (by omega) le_rfl warm vp
  rw [straight] at there
  have forward (k : ℕ) (left : i ≤ k+110) (right : k ≤ i+64)
      (member : belonging j.A o (pitch j o k) v) :
      belonging j.A o (pitch j o (k+1)) v ∧ j.contact (pitch j o k) true v := by
    obtain ⟨r,endR,vr,shortR,act⟩ := later ed (k:=k+1) (by unfold Stage.around;omega) av done
    have Z := zone k left right r endR vr shortR
    have low := (warmCharge j.s c 44).trans ((paidBefore j.s c le_rfl).trans cut.le)
    rw [←straight] at act
    obtain ⟨q,claim⟩ := Z.tests.classify (j.protocol (Sprout.funds j)) j.clearClock
      j.orders (i:=1) (by decide) ((geared j.s c).trans_le (low.trans vr)) le_rfl act
    have bound : q ≤ 1+43 := claim.limited
    have use := inwardPaid (i:=0) Z (by omega) le_rfl claim v
      ⟨(paidBefore _ _ (by omega)).trans cut.le,vr⟩
    rw [straight,straight,Nat.add_zero] at use
    exact use member
  have upto : ∀ k, i-110+l ≤ k → k ≤ m → belonging j.A o (pitch j o k) v := by
    intro k lo
    induction k,lo using Nat.le_induction with
    | base => exact fun _ => there
    | succ k hk ih =>
      intro km
      exact (forward k (by omega) (by omega) (ih (by omega))).1
  have here := upto m (by omega) le_rfl
  exact ⟨here,(forward m (by omega) (by omega) here).2⟩

end TouchStrip
end
end Gacs.Paper.Frontier.Cradle.Glass.Phase
