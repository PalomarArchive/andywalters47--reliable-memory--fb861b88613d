module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactPivot

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Impact
open Seventeen.Locus
variable {O : ℤ} {D : Bool}

/-- A post-strike row that is already in the age ramp at
z + 1000 H leaves enough time for the pre-strike inspection.
Use one protected pitch at the real start. -/
theorem oldFloor (init : j.startBirth) (sight : deepPast j.s j.L j.h o t)
    (old : Mature (atCell j.A ⟨o,t⟩) (12000*j.s.Q)) :
    50000*j.s.high < t := by
  have room := room_of_width j.s (Assembly.receiver.room g)
  have size := stockWidth j
  have pos : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  by_contra! small
  have width : 1000000*(j.s.B:ℤ) ≤ (j.s.next.B:ℤ) := by
    rw [(limits j.s).1]
    exact_mod_cast Nat.mul_le_mul_right j.s.B (show 1000000 ≤ j.s.Q by omega)
  have clear : FirstHue.cone j o 75000 t := by
    intro z edge w when
    apply Fourteen.cover
    rintro r _ cost ⟨l,inside,bad⟩
    have dist : 100*|l-o| ≤ 9*(j.s.next.B:ℤ) := by
      change |z-o| ≤ ((75000:ℕ):ℤ)*j.s.B at edge
      change l ∈ Ten.I j.s.B z true at inside
      have bound := Ten.in_I.mp inside
      simp only [ite_true] at bound
      rw [abs_le] at edge
      rcases le_total 0 (l-o) with b|b
      · rw [abs_of_nonneg b];omega
      rw [abs_of_nonpos b];omega
    have inside₀ : t ≤ reachSpan j.s :=
      small.trans (mul_le_mul_of_nonneg_right (le_trans (by norm_num : (50000:Time) ≤ 10000000)
        (le_mul_of_one_le_right zero_le (by exact_mod_cast (show 1 ≤ j.s.Q by omega)))) zero_le)
    have span : t < attribSpan j.s := lt_of_lt_of_le
      (lt_add_of_le_of_pos inside₀ (by positivity : 0 < 6*j.s.high)) (inside_full j.s)
    exact sight l dist r (cost.trans (add_le_add_left when _)) (span.trans_le le_add_self) bad
  have funds := (Gap15.affordable room).cover
  unfold lossJ budgetJ at funds
  rw [show attribUnits = 846302829 by decide] at funds
  have early : t < ((75000+1:ℕ):Time)*j.s.low := by
    have rate := (limits j.s).2.2.2.2
    have wait := (limits j.s).2.2.1
    norm_num
    rw [← NNReal.coe_le_coe] at rate small
    rw [← NNReal.coe_lt_coe] at wait ⊢
    push_cast at rate small wait ⊢
    linarith only [small,rate,wait]
  have present : j.present o t := ((Assembly.receiver.design g).present _ _).mpr old.live.1
  have speed := (Cradle.Splice.young j init (by omega) clear early present old.live).2
  apply old.age.not_gt
  change (j.data o t).core.val.age.val + 12000*j.s.Q < j.s.U-1
  omega

theorem MatureLine.room (line : MatureLine (g:=g) j o (z+1000*j.s.high) w dye)
    (init : j.startBirth) (birth : j.startNear o t)
    (hit : hitAt j.s j.L j.h o 0 false y z)
    (start : z+1000*j.s.high ≤ w) (stop : w ≤ t) :
    ∃ v r, 2*j.s.high ≤ v ∧ v+267*j.s.high < r ∧ r+40000*j.s.high = z ∧
      z+1000*j.s.high ≤ v+reachSpan j.s := by
  obtain ⟨i,zone,dry⟩ := refuge birth hit
  have ctr := zone.interior
  have site : i < j.s.Q := by unfold Stage.inside at ctr;omega
  have late := oldFloor init (dry _ (start.trans stop))
    (line _ ⟨le_rfl,start⟩ i site).1
  have pos := positive j
  obtain ⟨v,h⟩ := exists_add_of_le (show 40400*j.s.high ≤ z by
    rify at late pos ⊢;linarith only [late,pos])
  refine ⟨v,v+400*j.s.high,?_,?_,?_,?_⟩
  · rify at late pos h ⊢;linarith only [late,pos,h]
  · exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) pos) _
  · rw [h];ring
  refine le_trans ?_ (add_le_add_right (shortSpan j) _)
  rify at h pos ⊢;linarith only [h,pos]
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

