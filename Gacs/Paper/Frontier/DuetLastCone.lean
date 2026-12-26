module

public import Gacs.Paper.Frontier.DuetLastConeGoal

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

theorem lastCone : LastCone := by
  intro g j o y z w t h i birth hit safe floor stop span short k site v after walks
  have done := walks.date
  by_cases dry : v+20*j.s.high ≤ z
  · have area : Search j.s j.L j.h (pitch j o k) w v :=
      ⟨beforeDry birth hit dry k site,floor,done.trans span⟩
    exact j.see area (by simp) after.le le_rfl
  have dist : i-k+(k-i) ≤ 600000120 := by
    by_contra! far
    have far' : (600000120:Time) < ((i-k+(k-i):ℕ):Time) := by exact_mod_cast far
    have ratio := (limits j.s).2.2.2.2
    have speed := (limits j.s).2.2.1
    have price := mul_lt_mul_of_pos_right far' speed
    have late := lt_of_not_ge dry
    unfold Cradle.Glass.arrives at walks
    rify at ratio price walks short late
    linarith only [ratio,price,walks,short,late]
  have near : Stage.around i Curtain.radius k := by
    have wide : 600000120 ≤ Curtain.radius := by decide
    exact ⟨by omega,by omega⟩
  intro q early seen
  change v < q+j.s.high at seen
  have late : j.s.high < q := lt_of_add_lt_add_right
    ((two_mul j.s.high).symm.le.trans_lt ((floor.trans after.le).trans_lt seen))
  have guard := safe k near q ⟨zero_le,early.trans (done.trans stop)⟩
  exact ⟨⟨fun _ small => (late.not_ge small).elim,fun _ => guard⟩,guard⟩

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

