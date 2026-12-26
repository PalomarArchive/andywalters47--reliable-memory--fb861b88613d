module

public import Gacs.Paper.Frontier.DuetTwoCutsGoal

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

/-- Price the phase gap on one actually held stack of physical letters;
the first incomplete dwell is charged as well. -/
theorem inGap (trace : Cradle.Splice.Watched j (pitch j o i) o v w)
    (started : v+j.s.high < a) (left : a+40000*j.s.high = z)
    (last : z+288*j.s.high ≤ w) :
    posAge j (pitch j o i) (z+288*j.s.high) ≤ posAge j (pitch j o i) a+460 := by
  have funds := Gap15.affordable (s:=j.s) (room_of_width j.s (Assembly.receiver.room g))
  have ab : a ≤ z+288*j.s.high := le_self_add.trans (left.le.trans le_self_add)
  obtain ⟨track⟩ := trace.track started ab last
  have amount := (Cradle.Splice.meter j funds track
    (trace.run _ (started.trans_le ab) last).1.former).2.1
  have elapsed : a+(track.n:Time)*j.s.low ≤ z+288*j.s.high+j.s.high := track.elapsed
  have charge : (track.n:Time)*j.s.low ≤ 40289*j.s.high := by
    apply le_of_add_le_add_left (a:=a)
    refine elapsed.trans_eq ?_
    rw [←left];ring
  have small : track.n ≤ 60434 := by
    apply (Nat.cast_le (α:=Time)).mp
    apply le_of_mul_le_mul_right _ (limits j.s).2.2.1
    have rate := (limits j.s).2.2.2.2
    have nonneg := NNReal.coe_nonneg j.s.low
    rify at charge rate ⊢
    linarith only [charge,rate,nonneg]
  change 132*posAge j (pitch j o i) (z+288*j.s.high) ≤
    132*posAge j (pitch j o i) a+track.n+132 at amount
  omega

theorem neighboursBound (traces : ∀ i < j.s.Q, Cradle.Splice.Watched j (pitch j o i) o v w)
    (started : v+267*j.s.high < t) (last : t ≤ w) (i k : ℕ) (a₁ : i < j.s.Q) (a₂ : k < j.s.Q) :
    posAge j (pitch j o i) t ≤ posAge j (pitch j o k) t+5*j.s.Q := by
  have funds := Gap15.affordable (s:=j.s) (room_of_width j.s (Assembly.receiver.room g))
  exact Cradle.Splice.diffuse (f:=fun q => posAge j (pitch j o q) t)
    (fun l hx => Cradle.Splice.skew j funds hx (traces l (by omega))
      (traces _ hx) started last) i k a₁ a₂

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

