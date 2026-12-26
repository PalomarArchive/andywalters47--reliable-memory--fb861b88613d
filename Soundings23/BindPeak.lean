module

public import Soundings23.PeakEnd23

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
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
open WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage
open Stage.Doom
open Spine Spine.Passage.Chain
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {a b t v u w h r p q z c l d s E T : Time}
    {i k n m : ℕ} {e : j.New} {D : Bool}

theorem sunsetPaid (p : j.RecoveryWindow) (s : Six.Schedule p)
    (dry : j.clearBand p.y (z+18*j.s.high) T)
    (first : p.u ≤ z+21*j.s.high)
    (after : z+2000*halfRead j.s ≤ s.summit)
    (endAt : s.summit ≤ T)
    (date : a+4*j.s.high=s.summit) :
    Sunset j p.y a ∧ launchRow j p.y a := by
  have Q := stockWidth j
  have H := Span.wide j
  have hi := Damage.positive j.s
  have pre := s.above
  have started : p.u ≤ a := by rify at first date H after hi ⊢;linarith only [first,date,H,after,hi]
  have begun : a+3*j.s.high < s.summit := by
    rify at date hi ⊢;linarith only [date,hi]
  have live (u : Time) (date₀ : u ∈ Set.Icc a (a+3*j.s.high)) : members j.r j.h p.y u := by
    by_contra bad
    have lo := date₀.1
    have up := date₀.2.trans begun.le
    obtain ⟨r,⟨_,y,zone,_,hit⟩,rb,ur⟩ := (pre.measured u ⟨started.trans lo,up⟩).2.2 bad
    have small : j.reach p.y y := by
      rw [Ten.in_I] at zone
      simp only [Bool.false_eq_true,ite_false] at zone
      unfold Stage.reach;omega
    apply dry y small r _ (rb.trans (add_le_add_left (up.trans endAt) _)) hit
    rify at ur lo date after H hi ⊢
    linarith only [ur,lo,date,after,H,hi]
  have aa := live a ⟨le_rfl,le_self_add⟩
  refine ⟨?_, fun u h => ⟨(live u h).1,(live u h).2.2⟩⟩
  have high := pre.summit
  have low := pre.young a ⟨started,lt_of_le_of_lt le_self_add begun⟩
  unfold Stage.beforeEnd at low high
  have run := pre.life.during started (le_self_add.trans begun.le) le_rfl
  have cost := j.body_drift (n:=4) run (by simpa using date.ge)
    (fun u h => (pre.measured _ ⟨started.trans h.1,h.2⟩).2.1)
  change (stateRow j.r j.h p.y s.summit s.pivot).age.val ≤
    (stateRow j.r j.h p.y a s.pivot).age.val+2*4+2 at cost
  intro i on
  have common := Nat.lt_of_succ_lt pre.core.inner.2
  have step := pitch_distance (n:=j.s.Q) aa.2.1 on _ common (by omega) (by omega)
  have back := pitch_distance (n:=j.s.Q) aa.2.1 common _ on (by omega) (by omega)
  omega

theorem summitPrice (init : j.startBirth)
    (p : j.RecoveryWindow) (s : Six.Schedule p)
    (first : p.u ≤ z+21*j.s.high)
    (after : z+2000*halfRead j.s ≤ s.summit)
    (dry : j.clearBand p.y (z+18*j.s.high) T)
    (mem : belonging j.A p.y y T)
    (prev : ∀ c, z+21*j.s.high ≤ c → c+3*j.s.high ≤ T → ¬captures j.r j.h p.y c)
    (owners : ∀ X b, LastOwner (g:=g) j p.y X b T → b < z+2000018*j.s.high) :
    T ≤ s.summit+1000000000000000000000000000*halfRead j.s := by
  by_contra! far
  have H := Span.wide j
  have hi := Damage.positive j.s
  have pos := Thrust.positive j
  obtain ⟨X,b,owner⟩ := FirstInk.latest (g:=g) (j:=j) mem
  have old := owners X b owner
  have endAt : s.summit ≤ T := le_self_add.trans far.le
  obtain ⟨a,ea⟩ := exists_add_of_le (show 4*j.s.high ≤ s.summit by
    rify at H hi after ⊢;linarith only [H,hi,after,NNReal.coe_nonneg z])
  rw [add_comm] at ea
  obtain ⟨hot,birth⟩ := sunsetPaid p s dry first after endAt ea.symm
  let r := s.summit + 6*length j.s
  let w := z+1300*halfRead j.s
  let d := z+18*j.s.high
  have bw : b+1202*halfRead j.s ≤ w := by
    unfold w;rify at H hi old ⊢;linarith only [H,hi,old]
  have dw : d+10*j.s.high+1202*halfRead j.s ≤ w := by
    unfold d w;rify at H hi ⊢;linarith only [H,hi]
  have warm : w+20000000000*j.s.high ≤ a := by
    unfold w;rify at H hi after ea ⊢;linarith only [H,hi,after,ea]
  have wr : w ≤ r := (le_self_add.trans warm).trans ((le_self_add.trans ea.ge).trans le_self_add)
  have short : r+11000000000*halfRead j.s ≤ T := by
    unfold r length;rify at far pos ⊢;linarith only [far,pos]
  obtain ⟨t,⟨rt,late⟩,cand,_⟩ := Home.slot (r:=r) init dry mem owner (dw.trans wr) (bw.trans wr) short
  have stop : t+3*j.s.high ≤ T := by
    rify at H hi short late ⊢;linarith only [H,hi,short,late]
  have tt := le_self_add.trans stop
  have own : LastOwner (g:=g) j p.y X b t :=
    ⟨owner.1,(le_self_add.trans bw).trans (wr.trans rt),fun y p pt => owner.2.2 y p (pt.trans tt)⟩
  have area : j.clearBand p.y d t := fun x h u l b => dry x h u l (b.trans (add_le_add_left tt _))
  have band : Thrust.Strip j p.y d w t := by
    refine ⟨init,area,le_self_add.trans dw,?_,cand.2.2⟩
    intro v interval y base role
    exact Blackout.noLate cand.2.2 own area (by omega) (bw.trans interval.1)
      (dw.trans interval.1) interval.2 interval.2 base role
  have room : a+5*length j.s ≤ t :=
    (add_le_add (le_self_add.trans ea.ge)
      (mul_le_mul_of_nonneg_right (by norm_num : (5:Time) ≤ 6) zero_le)).trans rt
  obtain ⟨c,wc,ct,stamp⟩ := band.sunStamp warm hot birth room
  have floor : z+21*j.s.high ≤ w := by
    unfold w;rify at H hi ⊢;linarith only [H,hi]
  exact prev c (floor.trans wc.le) ((add_le_add_left ct.le _).trans stop) stamp
end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
