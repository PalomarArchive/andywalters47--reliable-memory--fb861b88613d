module

public import Reach22.Stock

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Reach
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

open Spine Spine.Passage Spine.Passage.Chain

variable {E : Time} {D : Bool} {m : ℕ}


/-- Rewind a later mature witness on the quiet column across the
strike. The larger 30-million-Q bill still fits the earlier exclusion. -/
theorem uninjured (route : Spring.Route j e c X z x b)
    (late : b+5000*halfRead j.s ≤ z) (site : i < j.s.Q)
    (far : 30*(j.s.B:ℤ) ≤ |X-pitch j e.x i|)
    (early : b+1202*halfRead j.s ≤ v) (done : v ≤ e.v)
    (old : Stock j e.x (pitch j e.x i) v (15000000*j.s.Q)) : False := by
  by_cases paid : v+20*j.s.high ≤ z ∨ z+1202*halfRead j.s ≤ v
  · exact noLate route paid (by omega) early done old.home old.old
  push Not at paid
  obtain ⟨after,before⟩ := paid
  have pos := Damage.positive j.s
  have size := Span.wide j
  have cost : b+1202*halfRead j.s+1300*halfRead j.s ≤ v := by
    rify at size pos after late ⊢
    linarith only [size,pos,after,late]
  obtain ⟨p,eq⟩ := exists_add_of_le (le_add_self.trans cost)
  rw [add_comm] at eq
  have pv : p ≤ v := le_self_add.trans eq.ge
  have base := le_of_add_le_add_right (cost.trans eq.le)
  have cp : c ≤ p := le_self_add.trans (route.gap.trans (le_self_add.trans base))
  have floor : 4*j.s.high ≤ p := route.earlyFloor.le.trans cp
  obtain ⟨r,date⟩ := exists_add_of_le (show 2*j.s.high ≤ p from
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans floor)
  rw [add_comm] at date
  have ready : 2*j.s.high ≤ r := by
    rify at date floor ⊢
    linarith only [date,floor]
  have quiet := route.cluster.columns date.symm cp i site far
  have full : v ≤ p+((1:ℕ):Time)*Damage.stride j.s := by
    rw [Nat.cast_one,one_mul,Damage.stride]
    exact eq.le.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have prior := Glass.Barrier.rewind quiet ready date.symm 1 old
    (by unfold Damage.stepCost;omega) pv done full
  have clear : p+20*j.s.high ≤ z := by
    rify at size pos eq before ⊢
    linarith only [size,pos,eq,before]
  exact noLate route (.inl clear) (by unfold Damage.stepCost;omega) base
    (pv.trans done) prior.home prior.old

theorem columnFar (j : MachineStage g) (D : Bool)
    (far : 1000*(j.s.B:ℤ) ≤ |X-pitch j o i|) (count : k ≤ 120) :
    30*(j.s.B:ℤ) ≤ |X-site j (pitch j o i) D k| := by
  have width : 0 ≤ (j.s.B:ℤ) := by positivity
  have close : |site j (pitch j o i) D k - pitch j o i| ≤ 120*(j.s.B:ℤ) := by
    simp only [Spine.site,Locus.ray,add_sub_cancel_left,abs_mul,abs_of_nonneg (Int.natCast_nonneg k),
      abs_of_nonneg width]
    rw [show |sign D| = 1 by cases D <;> decide,mul_one]
    exact mul_le_mul_of_nonneg_right (by omega) width
  have triangle := abs_sub_le X (site j (pitch j o i) D k) (pitch j o i)
  omega

namespace Before
variable (f : Before j e c X z x b E)
include f

theorem slices (pick : StockEnd j e.x b E q n)
    (late : b+5000*halfRead j.s ≤ z) (enough : b+1202*halfRead j.s ≤ E)
    (side : sector j.s e.x (pitch j e.x i) D)
    (far : 1000*(j.s.B:ℤ) ≤ |X-pitch j e.x i|) :
    Slices j.A e.x (pitch j e.x i) D (q+1) e.v := by
  intro a t first order done short
  have ba : b ≤ a := pick.bq.trans (le_self_add.trans first)
  have floor : 2*j.s.high ≤ a :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans (f.floor.trans ba)
  have ca : c ≤ a+2*j.s.high := le_self_add.trans (f.base.trans (ba.trans le_self_add))
  have clean (k : ℕ) (cnt : k ≤ 120) :
      Quiet j.s j.L j.h (site j (pitch j e.x i) D k) a t := by
    obtain ⟨m,on,eq⟩ := locatedSite side cnt
    have dist := columnFar j D far cnt
    rw [eq] at dist ⊢
    exact (f.route.cluster.columns rfl ca m on dist).inside le_rfl done
  refine ⟨side,order,short,?_,?_,?_⟩
  · exact fun k cnt => j.quiet_column (clean k cnt) floor
  · exact fun k cnt _ range => j.quiet_see (clean k cnt) floor range.1 range.2
  intro k cnt v range y home old
  have av : a ≤ v := le_self_add.trans range.1
  rcases le_or_gt v E with prior|after
  · exact pick.stop v ⟨first.trans av,prior⟩ y home old
  obtain ⟨m,on,eq⟩ := locatedSite side cnt
  have dist := columnFar j D far cnt
  have stock : Stock j e.x (site j (pitch j e.x i) D k) v (15000000*j.s.Q) := ⟨home,old⟩
  rw [eq] at dist stock
  exact uninjured f.route late on dist (enough.trans after.le) (range.2.trans done) stock

theorem observation (pick : StockEnd j e.x b E q n)
    (late : b+5000*halfRead j.s ≤ z) (enough : b+1202*halfRead j.s ≤ E)
    (site : i < j.s.Q) (side : sector j.s e.x (pitch j e.x i) D)
    (far : 1000*(j.s.B:ℤ) ≤ |X-pitch j e.x i|)
    (early : q+1 ≤ a) (space : a+4000000000*j.s.high ≤ E) :
    ∃ t, a < t ∧ t ≤ E ∧ belonging j.A e.x (pitch j e.x i) t := by
  obtain ⟨t,lo,hi,mem⟩ := Slices.earlier (f.slices pick late enough side far)
    (j.slice_bound (Sprout.funds j)) (Sprout.stamped e.cap.1.2.2 site) early (space.trans f.done)
  exact ⟨t,lo,hi.trans space,mem⟩

end Before
end
end Gacs.Paper.Frontier.Cradle.Glass.Reach
