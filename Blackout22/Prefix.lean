module

public import Blackout22.Price

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Blackout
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
open Stage.Doom
open Spine Spine.Passage.Chain
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {a b t v u w h r p q z c l d s E : Time}
    {i k n m : ℕ} {e : j.New}

open Spine.Passage
variable {T : Time} {D : Bool}

/-- Clear service before a later strike. The last cohort may be
much later than the interval under consideration. -/
structure Prefix (j : MachineStage g) (o : ℤ) (c : Time) (X : ℤ) (z : Time)
    (x : ℤ) (b T q E : Time) : Prop where
  row : cohort j.r j.h o T
  owner : LastOwner (g:=g) j o x b T
  cluster : Damage.Cluster j o c T X z
  floor : 4*j.s.high ≤ c
  done : E ≤ T
  fee : E+20*j.s.high ≤ z
  early : max b (c+10*j.s.high)+1202*halfRead j.s ≤ q
  space : q+1300*halfRead j.s ≤ E

namespace Prefix
variable (f : Prefix j o c X z x b T q E)
include f

theorem dryTo (done : v ≤ T) (fee : v+20*j.s.high ≤ z) :
    j.clearBand o c v := by
  intro y on u lo hi
  exact f.cluster.pre done fee y on u (lo.trans_le (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 6) zero_le) _)) hi

theorem dry : j.clearBand o c E := f.dryTo f.done f.fee

theorem cq : c+10*j.s.high ≤ q :=
  (le_max_right _ _).trans (le_self_add.trans f.early)

theorem warm : 4*j.s.high ≤ q := f.floor.trans (le_self_add.trans f.cq)

theorem area : Coverage (g:=g) j o q E := (Damage.checked_from f.dry).later f.cq

theorem spent : Spent (g:=g) j o q E := by
  intro v range
  exact Blackout.spent f.row f.owner f.dry f.done v ⟨f.early.trans range.1,range.2⟩

theorem uninjured (site : i < j.s.Q)
    (far : 30*(j.s.B:ℤ) ≤ |X-pitch j o i|) (early : q ≤ v) (done : v ≤ T)
    (old : Stock j o (pitch j o i) v (15000000*j.s.Q)) : False := by
  have pos := Damage.positive j.s
  have size := Span.wide j
  have cutoff := f.early.trans early
  by_cases clear : v+20*j.s.high ≤ z
  · exact Blackout.spent f.row f.owner (f.dryTo done clear) done v ⟨cutoff,le_rfl⟩
      _ old.home old.old
  by_cases late : z+1202*halfRead j.s+50*j.s.high ≤ v
  · have warm : z+40*j.s.high+10*j.s.high+1202*halfRead j.s ≤ v := by
      rify at late ⊢;linarith only [late]
    exact noLate f.row f.owner f.cluster.dry (by omega)
      ((add_le_add_left (le_max_left _ _) _).trans cutoff) warm done done old.home old.old
  have after := lt_of_not_ge clear
  have before := lt_of_not_ge late
  have cost : q+1300*halfRead j.s ≤ v :=
    f.space.trans (le_of_add_le_add_right (f.fee.trans after.le))
  obtain ⟨p,eq⟩ := exists_add_of_le (le_add_self.trans cost)
  rw [add_comm] at eq
  have pv : p ≤ v := le_self_add.trans eq.ge
  have base := le_of_add_le_add_right (cost.trans eq.le)
  have cp : c ≤ p := le_self_add.trans (f.cq.trans base)
  have floor : 4*j.s.high ≤ p := f.floor.trans cp
  obtain ⟨r,date⟩ := exists_add_of_le (show 2*j.s.high ≤ p from
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans floor)
  rw [add_comm] at date
  have ready : 2*j.s.high ≤ r := by
    rify at date floor ⊢
    linarith only [date,floor]
  have quiet := f.cluster.columns date.symm cp i site far
  have full : v ≤ p+((1:ℕ):Time)*Damage.stride j.s := by
    rw [Nat.cast_one,one_mul,Damage.stride]
    exact eq.le.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have prior := Glass.Barrier.rewind quiet ready date.symm 1 old
    (by unfold Damage.stepCost;omega) pv done full
  have clear : p+20*j.s.high ≤ z := by
    rify at size pos eq before ⊢
    linarith only [size,pos,eq,before]

  have start := f.early.trans base
  exact noLate f.row f.owner (f.dryTo (pv.trans done) clear) (by unfold Damage.stepCost;omega)
    ((add_le_add_left (le_max_left _ _) _).trans start)
    ((add_le_add_left (le_max_right _ _) _).trans start) le_rfl (pv.trans done) prior.home prior.old

theorem slices (side : sector j.s o (pitch j o i) D)
    (far : 1000*(j.s.B:ℤ) ≤ |X-pitch j o i|) :
    Slices j.A o (pitch j o i) D q T := by
  intro a t first order done short
  have floor : 2*j.s.high ≤ a :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans (f.warm.trans first)
  have ca : c ≤ a+2*j.s.high := le_self_add.trans (f.cq.trans (first.trans le_self_add))
  have clean (k : ℕ) (cnt : k ≤ 120) :
      Quiet j.s j.L j.h (site j (pitch j o i) D k) a t := by
    obtain ⟨m,on,eq⟩ := locatedSite side cnt
    have dist := Reach.columnFar j D far cnt
    rw [eq] at dist ⊢
    exact (f.cluster.columns rfl ca m on dist).inside le_rfl done
  refine ⟨side,order,short,?_,?_,?_⟩
  · exact fun k cnt => j.quiet_column (clean k cnt) floor
  · exact fun k cnt _ range => j.quiet_see (clean k cnt) floor range.1 range.2
  intro k cnt v range y home old
  have av : a ≤ v := le_self_add.trans range.1

  obtain ⟨m,on,eq⟩ := locatedSite side cnt
  have dist := Reach.columnFar j D far cnt
  have stock : Stock j o (site j (pitch j o i) D k) v (15000000*j.s.Q) := ⟨home,old⟩
  rw [eq] at dist stock
  exact f.uninjured on dist (first.trans av) (range.2.trans done) stock

theorem visits (site : i < j.s.Q) (side : sector j.s o (pitch j o i) D)
    (far : 1000*(j.s.B:ℤ) ≤ |X-pitch j o i|) (early : q ≤ a)
    (space : a+4000000000*j.s.high ≤ T) :
    ∃ t, a < t ∧ t ≤ a+4000000000*j.s.high ∧ belonging j.A o (pitch j o i) t :=
  Slices.earlier (f.slices side far)
    (j.slice_bound (Sprout.funds j)) (Sprout.stamped f.row site) early space

end Prefix

end
end Gacs.Paper.Frontier.Cradle.Glass.Blackout
