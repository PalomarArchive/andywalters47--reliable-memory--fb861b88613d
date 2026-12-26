module

public import Gacs.Paper.Frontier.DuetFirstLateBank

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

def Near (s : Level) (x y : ℤ) (n : ℕ) := ∃ e : ℤ, |e| ≤ (n:ℤ) ∧ y = x + e*s.B

/-- The original sampling collar, keeping only a local portion of the
high row and the undamaged physical calls up to the actual capture. -/
structure Patch (j : MachineStage g) (o X : ℤ) (a w t : Time) : Prop where
  start : a+j.s.high < w
  stop : w ≤ t
  span : t ≤ a+reachSpan j.s
  sc : ∀ x, Near j.s X x 700 →
    Seventeen.Locus.Column j.A x a t ∧ (∀ q ∈ Set.Icc a t, viewed j.A x q) ∧
      (∀ q ∈ Set.Icc a w, (atCell j.A ⟨x,q⟩).kind.live) ∧
      Twelve.colony x (atCell j.A ⟨x,w⟩).toHead = o

/-- At an unmasked utility digit every member after the poll is
actually local, regardless of intervening losses and grants. -/
def NoForeign : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o X : ℤ} {a w t : Time},
    Patch (g:=g) j o X a w t → ∀ q ∈ Set.Icc w t,
    (j.data X q).kind = .member → belonging j.A o X q

def Covered : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {w t : Time} {d : Bool}
    {m : Fin 2 → ℕ} {a : Time},
    FirstShield (g:=g) j o t m → 2*j.s.high ≤ a → a+j.s.high < w →
    w ≤ t → t ≤ a+reachSpan j.s →
    (∀ q ∈ Set.Icc a w, Cradle.Splice.Mark j o q d (lossJ j.s)) →
    ∀ f : Scalar.Symbols j.s, Twenty.outside m f.val →
    ∀ k : Scalar.Bits j.s (Ribbon.receiver305 g).degree,
    Patch (g:=g) j o (pitch j o (Caller.offset j.s f k)) a w t

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

