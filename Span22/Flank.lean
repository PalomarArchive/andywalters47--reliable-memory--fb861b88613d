module

public import Span22.Pin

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

namespace Flank
open Impact Spine Stage.RecoveryWindow Spread
variable {w s p : Time} {d : Bool}

abbrev P (j : MachineStage g) (o : ℤ) (d : Bool) (i : ℕ) :=
  pitch j o (Spine.edge j.s d i)

structure Strip (j : MachineStage g) (o : ℤ) (d : Bool) (i : ℕ) (a t : Time) : Prop where
  left : 1000 ≤ i
  right : i+1000 ≤ j.s.Q/2
  floor : 4*j.s.high ≤ a
  dry : Coverage (g:=g) j o a t
  spent : Spent (g:=g) j o a t
  row : cohort j.r j.h o t

def cost (j : MachineStage g) (o : ℤ) (d : Bool) (i : ℕ) (s t : Time) :=
  ∀ k, Stage.around i 200 k → ∀ z, s ≤ z+4200000000*j.s.high → z ≤ s+4200000000*j.s.high →
    z ≤ t → belonging j.A o (P j o d k) z → j.PaidExit (P j o d k) z

theorem step (j : MachineStage g) (o : ℤ) (d : Bool) (k l : ℕ) (fit : k+l < j.s.Q) :
    Spine.site j (P j o d k) d l = P j o d (k+l) := by
  cases d <;> simp [Spine.site,Locus.ray,P,pitch,Nineteen.place,Spine.edge,sign,
    Nat.cast_sub (by omega : k+l ≤ j.s.Q-1),Nat.cast_sub (by omega : k ≤ j.s.Q-1),
    Nat.cast_sub (by omega : 1 ≤ j.s.Q)] <;> ring

variable (ed : Strip j o d i a t)
include ed

theorem geom (loc : Stage.around i 300 k) : k < j.s.Q ∧ sector j.s o (P j o d k) d := by
  have mid := ed.right
  unfold Stage.around at loc
  have bound : k < j.s.Q := by omega
  refine ⟨bound, (sectorIndex bound).mpr ?_⟩
  cases d <;> simp [Twelve.center] <;> omega

theorem strips (loc : Stage.around i 300 k) : Slices j.A o (P j o d k) d a t :=
  surveyOfCoverage ed.dry ed.floor ed.spent (edgeInside _ (geom ed loc).1 _) (geom ed loc).2

theorem later (loc : Stage.around i 300 k) (start : a ≤ v) (done : v ≤ t) :
    ∃ p ≤ t, v ≤ p ∧ p ≤ v+4000000000*j.s.high ∧ belonging j.A o (P j o d k) p := by
  have ok := edgeInside j.s (geom ed loc).1 d
  have yes := Sprout.stamped ed.row ok
  rcases le_total t (v+4000000000*j.s.high) with h|h
  · exact ⟨t,le_rfl,done,h,yes⟩
  obtain ⟨u,l,r,mem⟩ := Slices.earlier (strips ed loc) (j.slice_bound (Sprout.funds j)) yes start h
  exact ⟨u,r.trans h,l.le,r,mem⟩

theorem front (loc : Stage.around i 300 k) (start : a ≤ u) (length : u ≤ v) (done : v ≤ t) :
    FrontTests j.A (P j o d k) u v := by
  have site := edgeInside j.s (geom ed loc).1 d
  have floor := ed.floor.trans start
  refine ⟨(mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 4) zero_le).trans floor,?_⟩
  intro y near z h l
  have test := ed.dry.front (start.trans (le_max_left u z))
    (max_le (length.trans done) (l.trans done)) (floor.trans (le_max_left u z)) le_self_add _ site
  exact test.test y near z (max_lt h (lt_add_of_pos_right z (mul_pos (by norm_num)
    (j.M.P.pos.trans_le j.M.P.ordered)))) (le_max_right _ _)
theorem actual (floor : a+20000000000*j.s.high ≤ s)
    (hot : cost j o d i s t)
    (early : s ≤ v+132000000*j.s.high) (late : v ≤ s+131000000*j.s.high)
    (done : v ≤ t) (loc : Stage.around i 65 m) :
    belonging j.A o (P j o d m) v ∧ j.contact (P j o d m) d v := by
  have pos := Damage.positive j.s
  have mid := ed.right
  have i0 := ed.left
  have room : a + 3320000000*j.s.high ≤ v := by
    rify at floor early pos ⊢;linarith only [floor,early,pos]
  have av := le_self_add.trans room
  obtain ⟨delay,eq⟩ := exists_add_of_le room
  let c := a + delay
  have cut : c+3320000000*j.s.high = v := by unfold c;rw [add_right_comm _ delay,←eq]
  have start : a ≤ c := le_self_add
  have cv : c ≤ v := le_self_add.trans cut.le
  have zone (k : ℕ) (left : i ≤ k+110) (right : k ≤ i+65) (p : Time)
      (stop : p ≤ t) (vp : v ≤ p) (short : p ≤ v+4000000000*j.s.high) :
      Spine.Zone (g:=g) j o (P j o d k) d c p := by
    have span : p ≤ c+11000000000*j.s.high := by
      apply short.trans
      rw [←cut,add_assoc,←add_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    refine ⟨strips ed (by unfold Stage.around; omega) start (cv.trans vp) stop span,?_,?_⟩
    · intro l lim;rw [step _ _ _ _ _ (by omega)];exact front ed (by unfold Stage.around;omega) start (cv.trans vp) stop
    intro l lim z date
    rw [step _ _ _ _ _ (by omega)]
    have zc := date.1
    have zp := date.2
    apply hot _ (by unfold Stage.around;omega) z _ _ (zp.trans stop)
    · rify at cut pos early zc ⊢;linarith only [cut,pos,early,zc]
    · rify at pos short late zp ⊢;linarith only [pos,short,late,zp]
  unfold Stage.around at loc
  obtain ⟨p,stop,vp,short,present⟩ := later ed (k:=i-110) (by unfold Stage.around;omega) av done
  have stand := zone (i-110) (by omega) (by omega) p stop vp short
  have warm : beginRim j.s c ≤ v :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 3320000000) zero_le) _).trans cut.le
  have mem : belonging j.A o (Spine.site j (P j o d (i-110)) d 0) p := by
    rw [step _ _ _ _ _ (by omega),Nat.add_zero];exact present
  obtain ⟨n,proof⟩ := stand.tests.classify (j.protocol (Sprout.funds j)) j.clearClock j.orders
    (i:=0) (by decide) ((geared j.s c).trans_le (warm.trans vp)) le_rfl mem
  have cnt : n ≤ 43 := proof.limited
  obtain ⟨l,_,endAt,there⟩ := alongLine stand.tests stand.safe proof (by omega) le_rfl warm vp
  have lim := proof.distance.1
  rw [step _ _ _ _ _ (by omega)] at there
  have forward (k : ℕ) (left : i ≤ k+110) (right : k ≤ i+65)
      (member : belonging j.A o (P j o d k) v) :
      belonging j.A o (P j o d (k+1)) v ∧ j.contact (P j o d k) d v := by
    obtain ⟨r,endR,vr,shortR,act⟩ := later ed (k:=k+1) (by unfold Stage.around;omega) av done
    have Z := zone k left right r endR vr shortR
    have low := (warmCharge j.s c 44).trans ((paidBefore j.s c le_rfl).trans cut.le)
    rw [←step j o d k 1 (by omega)] at act
    obtain ⟨q,claim⟩ := Z.tests.classify (j.protocol (Sprout.funds j)) j.clearClock
      j.orders (i:=1) (by decide) ((geared j.s c).trans_le (low.trans vr)) le_rfl act
    have bound : q ≤ 1+43 := claim.limited
    have use := inwardPaid (i:=0) Z (by omega) le_rfl claim v
      ⟨(paidBefore _ _ (by omega)).trans cut.le,vr⟩
    rw [step _ _ _ _ _ (by omega),step _ _ _ _ _ (by omega),Nat.add_zero] at use
    exact use member
  have upto : ∀ k, i-110+l ≤ k → k ≤ m → belonging j.A o (P j o d k) v := by
    intro k lo
    induction k,lo using Nat.le_induction with
    | base => exact fun _ => there
    | succ k hk ih =>
      intro km
      exact (forward k (by omega) (by omega) (ih (by omega))).1
  have here := upto m (by omega) le_rfl
  exact ⟨here,(forward m (by omega) (by omega) here).2⟩


theorem ordinary (floor : a+20000000000*j.s.high ≤ s)
    (hot : cost j o d i s t)
    (early : s ≤ v+132000000*j.s.high) (late : v ≤ s+131000000*j.s.high)
    (done : v ≤ t) (loc : Stage.around (Spine.edge j.s d i) 64 m) :
    belonging j.A o (pitch j o m) v ∧ j.contact (pitch j o m) true v := by
  have l := ed.left
  have r := ed.right
  cases d
  · unfold Stage.around Spine.edge at loc
    simp only [Bool.false_eq_true,↓reduceIte] at loc
    have reverse (k) (atK : Stage.around i 65 k) :=
      actual ed floor hot early late done atK
    have me := reverse (j.s.Q-1-m) (by unfold Stage.around;omega)
    have peer := reverse (j.s.Q-1-(m+1)) (by unfold Stage.around;omega)
    simp only [P,Spine.edge,Bool.false_eq_true,↓reduceIte,
      show j.s.Q-1-(j.s.Q-1-m)=m by omega] at me
    simp only [P,Spine.edge,Bool.false_eq_true,↓reduceIte,
      show j.s.Q-1-(j.s.Q-1-(m+1))=m+1 by omega] at peer
    exact ⟨me.1, opposite_contact.mp (by rw [show Gap15.near j.A (pitch j o m) true = pitch j o (m+1) from forward_site _ _ _];exact peer.2)⟩
  simp only [Spine.edge,ite_true] at loc
  exact actual ed floor hot early late done (m:=m) (by unfold Stage.around at *;omega)

end Flank
end
end Gacs.Paper.Frontier.Cradle.Glass.Phase
