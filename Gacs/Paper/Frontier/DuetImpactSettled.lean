module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactYoung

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

/-- All addresses were nonmembers for more than one lookback
before the print. Consequently a settled candidate after it
has a genuine capture in this very interval. -/
theorem Poll.settledRead (ballot : Poll (g:=g) j o z q a w dye)
    (bv : w ≤ v) (vt : v ≤ t) (budget : t ≤ j.s.next.high)
    (recorded : candidate j.r j.h o v) (full : patient j.r j.h o v) :
    ∃ r, w ≤ r ∧ r ≤ v ∧ captures j.r j.h o r := by
  let P (n : ℕ) := w ≤ (n:Time) ∧ candidate j.r j.h o n
  obtain ⟨k,rfl⟩ := grid_candidate j.r j.h o j.gridline recorded
  have ready : P k := ⟨bv,recorded⟩
  have existsP : ∃ n, P n := ⟨k,ready⟩
  let h : Time := Nat.find existsP
  obtain ⟨since,seen⟩ := Nat.find_spec existsP
  have early : h ≤ k := Nat.cast_le.mpr (Nat.find_min' existsP ready)
  have empty : vacantBefore j.r j.h o h := by
    rintro ⟨u,prior,edge,old⟩
    rcases lt_or_ge u w with left|right
    · have size : (Nineteen.lookback j.s:Time) = 2*(j.s.Q:Time)*j.s.high := by
        unfold Nineteen.lookback Level.high;push_cast;rfl
      have paid := (since.trans edge)
      rw [size,mul_assoc] at paid
      have warm := ballot.warm
      rw [mul_assoc] at warm
      have pos := positive j
      have large := width j
      have early : a+j.s.high < u := by
        rify at paid pos warm large ⊢;linarith only [paid,pos,warm,large]
      have site : 0 < j.s.Q := by have := (stages j.s).1;omega
      exact ((ballot.vote _ site).1.1 u early left.le).1.former (Sprout.stamped old.2.2 site).2
    obtain ⟨m,rfl⟩ := grid_candidate j.r j.h o j.gridline old
    exact Nat.find_min existsP (Nat.cast_lt (α:=Time) |>.mp prior) ⟨right,old⟩
  obtain ⟨r,le,endAt,snap,_⟩ := Nineteen.first_packet j.gridline seen (.inl empty)
    early (vt.trans (budget.trans le_add_self)) recorded full
  exact ⟨r,since.trans le,endAt,snap⟩
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

