module

public import Shoulder22.Letters
public import Shoulder22.Wing

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Shoulder
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Spine.Passage.Chain

namespace Route
variable (route : Route j e c X z x b)
include route

theorem fallback (near : b ≤ z+2000000*j.s.high)
    (close : 16*z ≤ 16*b+halfRead j.s)
    (mid : Stage.inside j.s i 1000000000000000)
    (safe : j.cleanStrip e.x i 1000000000000000 c e.v) (site : i < j.s.Q)
    (F : Frame j e.x b z e.v s q n) (start : q = max b z+250000*j.s.high)
    (lo : q+1+6600000000*j.s.high ≤ v)
    (hi : v ≤ q+1+3000000000000*j.s.high)
    (mem : belonging j.A e.x (pitch j e.x i) v) :
    4*posAge j (pitch j e.x i) v + 8000000000048 ≤ j.s.Q := by
  obtain ⟨r,date⟩ := route.resetDate
  have stop := hi.trans F.window.horizon
  have pos := Damage.positive j.s
  have one := unit j
  have early : max b z ≤ z+2000000*j.s.high := max_le near le_self_add
  have paid : 16*max b z ≤ 16*b+halfRead j.s := by
    rcases max_choice b z with h|h
    · rw [h];exact le_self_add
    rw [h];exact close
  have big : 160000000000000000*j.s.high ≤ halfRead j.s :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast stockWidth j) zero_le
  have time : v ≤ b+1300*halfRead j.s := by
    have limit := F.limit
    rify at pos hi limit big ⊢
    linarith only [pos,hi,limit,big]
  have short : v ≤ z+100000000000000*j.s.high := by
    rify at pos start early hi one ⊢
    linarith only [pos,start,early,hi,one]
  have past : r ≤ v :=
    (le_self_add.trans date.le).trans ((le_max_left _ _).trans (le_self_add.trans
      (start.ge.trans (le_self_add.trans (le_self_add.trans lo)))))
  refine route.low date stop (beforeCompute j date time) short mid safe site past ?_ mem
  rify at pos hi big one paid start date ⊢
  linarith only [pos,hi,big,one,paid,start,date]

theorem settling (near : b ≤ z+2000000*j.s.high)
    (close : 16*z ≤ 16*b+halfRead j.s)
    (mid : Stage.inside j.s i 1000000000000000)
    (safe : j.cleanStrip e.x i 1000000000000000 c e.v) (site : i < j.s.Q)
    (F : Frame j e.x b z e.v s q n) :
    ∃ v, q+1+6600000000*j.s.high ≤ v ∧ v+900000000001*j.s.high ≤ q+1+3000000000000*j.s.high ∧
      Settling (g:=g) j e.x v := by
  obtain ⟨v,first,stop,full⟩ := Spine.Passage.Chain.body F.window
  refine ⟨v,first,stop,full,?_⟩
  rcases F.stock.mark with eq|old
  · exact ⟨i,site,route.fallback near close mid safe site F eq first (le_self_add.trans stop)
      (Sprout.stamped (full v ⟨le_rfl,le_self_add⟩).cohort site)⟩
  exact F.sideAge old first (le_self_add.trans stop)

end Route

end
end Gacs.Paper.Frontier.Cradle.Glass.Shoulder
