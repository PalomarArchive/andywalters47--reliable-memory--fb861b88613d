module

public import Gacs.Paper.Frontier.DuetReserve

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
open Fifteen Seventeen
namespace Ridge
variable {x X O Y : ℤ} {D : Bool} {p q : Time}

/-- Consecutive sites genuinely interrupted since the poll. A
member cannot have been served through the next pitch while that
pitch was still following the same nonmember or vacancy history. -/
structure Line (j : MachineStage g) (o x : ℤ) (D : Bool) (a t p q : Time)
    (τ : ℕ → Time) : Prop where
  direct : sector j.s o x D
  floor : a+j.s.high < p
  finish : q ≤ t
  length : q ≤ p+6999900000*j.s.high
  span : t ≤ a+reachSpan j.s
  scan : ∀ n ≤ 120, (Seventeen.Locus.Column j.A ((ray j.s x D).place n) a t ∧
    ∀ v ∈ Set.Icc a t, viewed j.A ((ray j.s x D).place n) v)
  allDates : ∀ n ≤ 43, τ n ∈ Set.Icc p q
  disturbed : ∀ n ≤ 43, ¬Seventeen.Locus.Column.unbroken j.A ((ray j.s x D).place n) a (τ n)
  atSource : ∀ n ≤ 43, let y := (ray j.s x D).place n
    (j.data y (τ n)).kind ≠ .latent ∧ (j.data y (τ n)).kind ≠ .member
  through : ∀ n < 43, ∀ v ∈ Set.Ioc (τ n) (τ (n+1)),
    (j.data ((ray j.s x D).place (n+1)) v).kind ≠ .member

/-- A final covered position leaves a break in every putative
ordered sequence of forty-four physical losses. No synchronized
ages, grant dates or bound on the time to capture is assumed. -/
def Continuity : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {i : ℕ} {D : Bool} {a t p q : Time}
    {τ : ℕ → Time}, i < j.s.Q → belonging j.A o (pitch j o i) t →
    ¬Line (g:=g) j o (pitch j o i) D a t p q τ

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

