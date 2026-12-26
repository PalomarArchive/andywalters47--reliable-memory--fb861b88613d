module

public import Gacs.Paper.Frontier.DuetShortBridge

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

variable {y : ℤ}

theorem throughColumn (voted : Cradle.Splice.Voted j o a w dye) (after : a+j.s.high < w)
    (i : ℕ) (site : i < j.s.Q) (span : w ≤ v+reachSpan j.s)
    (atI : Seventeen.Locus.Column j.A (pitch j o i) v w ∧
      ∀ z ∈ Set.Icc v w, viewed j.A (pitch j o i) z) :
    Cradle.Splice.Dye j.A (pitch j o i) o v w dye := by
  obtain ⟨high,own,tint⟩ := postHigh voted after i site
  have funds := Gap15.affordable (s:=j.s) (room_of_width j.s (Assembly.receiver.room g))
  have room : 2496*j.s.Q+15000000*j.s.Q ≤ lossJ j.s := by
    unfold lossJ budgetJ
    rw [show attribUnits=846302829 by decide]
    omega
  have back := Cradle.Splice.rewind (j.table funds) j.orders atI.1 atI.2 span own high room
    le_rfl le_rfl
  refine ⟨back,?_⟩
  intro t start endAt
  obtain ⟨_,_,⟨hold⟩⟩ := back t start endAt
  exact (Cradle.Splice.flows (Cradle.Splice.fixed j) hold).trans tint

theorem bridgeEnd (voted : Cradle.Splice.Voted j o a w dye) (after : a+j.s.high < w)
    (i : ℕ) (site : i < j.s.Q) (flow : Cradle.Splice.Dye j.A (pitch j o i) o v w dye)
    (start : v+j.s.high < b) (before : b ≤ w) :
    Mature (atCell j.A ⟨pitch j o i,b⟩) (15002496*j.s.Q) ∧
    Twelve.colony (pitch j o i) (atCell j.A ⟨pitch j o i,b⟩).toHead = o ∧
    (atCell j.A ⟨pitch j o i,b⟩).color = dye := by
  have funds := Gap15.affordable (s:=j.s) (room_of_width j.s (Assembly.receiver.room g))
  have high := (postHigh voted after i site).1
  obtain ⟨_,base,⟨hold⟩⟩ := flow.1 b start before
  have earlier := hold.older_role (j.table funds) high
  refine ⟨⟨earlier.live,earlier.former,earlier.age.trans (Nat.add_le_add_left ?_ _)⟩,
    base,flow.2 b start before⟩
  have bound : hold.n ≤ 15000000*j.s.Q := hold.charges
  omega

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

