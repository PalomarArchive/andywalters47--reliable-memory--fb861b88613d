module

public import Gacs.Paper.Frontier.DuetPaidFork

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

/-- An early impact is compatible with the actual mature sheet from
a later first conversion. Only calls *after* the impact pay for it.
The old-owner alternative records the position and date of that member. -/
theorem postStrike : PostStrike := by
  intro g j o y t z birth cap hit cost
  have funds := Gap15.affordable (s:=j.s) (room_of_width j.s (Assembly.receiver.room g))
  have size := (stages j.s).1
  have positive : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  obtain ⟨v,w,win⟩ := Cradle.Glass.dates j.s (le_add_self.trans_lt cost)
  let a := max v (z+20*j.s.high)
  let q := t-500*(j.s.Q:Time)*j.s.high
  have after : z+20*j.s.high ≤ a := le_max_right _ _
  have start : a+267*j.s.high < w := by
    have wide : 3*j.s.high ≤ (j.s.Q:Time)*j.s.high :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show 3 ≤ j.s.Q by omega)) zero_le
    rcases le_total (z+20*j.s.high) v with lt|gt
    · rw [show a = v from max_eq_left lt]; exact win.back
    rw [show a = _ from max_eq_right gt]
    have eq := win.berth
    rw [mul_assoc] at cost eq
    rify at wide positive cost eq ⊢
    linarith only [wide,positive,cost,eq]
  have span : t ≤ a+reachSpan j.s := win.scope.trans (add_le_add_left (le_max_left _ _) _)
  have check := paidBirth birth hit after span
  have date : q ≤ t := tsub_le_self
  have earlier : a+j.s.high < q :=
    lt_of_le_of_lt (add_le_add_right (le_mul_of_one_le_left zero_le
      (by norm_num : (1:Time) ≤ 267)) _) (start.trans_le (le_self_add.trans win.fee.le))
  have row := (cap.2.1 t le_rfl le_self_add).1.cohort
  rcases realFork (g:=g) j (i:=0) funds (by omega) row (check.check 0 (by omega))
      check.span earlier le_rfl win.end₀ le_self_add with old|⟨x,base,mature⟩
  · exact .inl old
  exact .inr ⟨a,w,_,after,start,win.berth,
    paidDated (g:=g) j funds (check.short date) base mature start win.fee⟩

#print axioms postStrike

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

