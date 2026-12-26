module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetChainClosed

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


namespace Spine

variable {y : ℤ}

namespace Passage
open Seventeen.Locus

namespace Chain

/-- Same post-stock conditions on a longer prefix. The additional
14 billion dwells are for the last rolling observation only. -/
structure Extended (j : MachineStage g) (o : ℤ) (a t : Time) : Prop where
  dry : Coverage (g:=g) j o a t
  row : cohort j.r j.h o t
  floor : 4*j.s.high ≤ a
  spent : Spent (g:=g) j o a t
  room : a+3014000000000*j.s.high ≤ t
  young : ∀ v ∈ Set.Icc a (a+3014000000000*j.s.high),
    ∀ x, belonging j.A o x v → posAge j x v < j.s.U-1

/-- Only the charge and lack of support on actual physical exits
are used in constructing the linked body before any no-cut test. -/
structure PaidBand (j : MachineStage g) (o : ℤ) (a t : Time) : Prop where
  dry : Coverage (g:=g) j o a t
  row : cohort j.r j.h o t
  floor : 4*j.s.high ≤ a
  spent : Spent (g:=g) j o a t
  room : a+3014000000000*j.s.high ≤ t
  paid : ∀ v ∈ Set.Icc a (a+3014000000000*j.s.high),
    ∀ x, belonging j.A o x v → j.PaidExit x v

theorem Extended.paidBand (W : Extended (g:=g) j o a t) : PaidBand (g:=g) j o a t :=
  ⟨W.dry,W.row,W.floor,W.spent,W.room,
    fun v date x here => Stage.paid_young (j:=j) (x:=x) (u:=v) here.2 (W.young v date x here)⟩

def Body : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {a t : Time},
    Extended (g:=g) j o a t →
    ∃ v, a+6600000000*j.s.high ≤ v ∧ v+900000000001*j.s.high ≤ a+3000000000000*j.s.high ∧
      ∀ z ∈ Set.Icc v (v+900000000001*j.s.high), members j.r j.h o z

def YoungSide : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o x : ℤ} {a w b t q v : Time} {n : ℕ} {d : Bool},
    j.startBirth → Dry (g:=g) j o t → AfterGap (g:=g) j o x b → 2*j.s.high ≤ a →
    a+267*j.s.high < w → w+1033*(j.s.Q:Time)*j.s.high = b →
    Cradle.Splice.Voted j o a w d → LastStock (g:=g) j o b t q n →
    Extended (g:=g) j o (q+1) t →
    q+1+6600000000*j.s.high ≤ v → v ≤ q+1+3000000000000*j.s.high →
    ∃ k < j.s.Q, 4*posAge j (pitch j o k) v + 8000000000048 ≤ j.s.Q

def Bridge : Prop := ImpactStart → Cradle.Glass.EarlyRest


end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

