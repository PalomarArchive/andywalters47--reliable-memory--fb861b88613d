module

public import Gacs.Paper.Frontier.DuetLastPrinted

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

def AfterGap (j : MachineStage g) (o x : ℤ) (b : Time) :=
  belonging j.A o x b ∧
    ∀ y u, u < b → b ≤ u+600*(j.s.Q:Time)*j.s.high → ¬belonging j.A o y u

def LastOwner (j : MachineStage g) (o x : ℤ) (b t : Time) :=
  AfterGap (g:=g) j o x b ∧ b ≤ t ∧
  ∀ y q, q ≤ t → AfterGap (g:=g) j o y q → q ≤ b

def Latest : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o y : ℤ} {t : Time}, belonging j.A o y t →
    ∃ x b, LastOwner (g:=g) j o x b t

def NewPass : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o x : ℤ} {b t : Time}, j.startBirth →
    Dry (g:=g) j o t → LastOwner (g:=g) j o x b t →
    ∃ a w d, 2*j.s.high ≤ a ∧ a+267*j.s.high < w ∧
      w+1033*(j.s.Q:Time)*j.s.high = b ∧ b = a+1200*(j.s.Q:Time)*j.s.high ∧
      Cradle.Splice.Voted j o a w d

def NoRelapse : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o x y : ℤ} {b t : Time}, Dry (g:=g) j o t →
    belonging j.A o y t → LastOwner (g:=g) j o x b t →
    ∀ z v, b+1200*(j.s.Q:Time)*j.s.high ≤ v → v ≤ t →
      Twelve.colony z (atCell j.A ⟨z,v⟩).toHead = o →
      ¬Mature (atCell j.A ⟨z,v⟩) (15000000*j.s.Q)

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

