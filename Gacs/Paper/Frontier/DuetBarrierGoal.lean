module

public import Gacs.Paper.Frontier.DuetLossDelivered
public import Gacs.Paper.Frontier.TintSlice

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

namespace Barrier
variable {n m : ℕ} {l r : Time}

/-- A vacancy or, above the bottom level, a letter which does not
have the color of the row. Only there does the color of an occupied
site stay fixed. -/
def Bad (j : MachineStage g) (dye : Bool) (x : ℤ) (v : Time) :=
  (j.data x v).kind = .vac ∨ j.s.n ≠ 0 ∧ (atCell j.A ⟨x,v⟩).color ≠ dye

/-- The prepared band has the color of the ballot until the poll. -/
structure Dyed (j : MachineStage g) (dye : Bool) (X : ℤ) (a w : Time) : Prop where
  wide : a+4*j.s.high ≤ w
  hue : ∀ x, Near j.s X x 700 → ∀ v, a ≤ v → v ≤ w → (atCell j.A ⟨x,v⟩).color = dye

/-- This pitch is or will be bad, with neither a member
nor an intervening different letter before that date. -/
def Blocked (j : MachineStage g) (dye : Bool) (x : ℤ) (v : Time) :=
  ∃ t, v ≤ t ∧ Bad (g:=g) j dye x t ∧
    ∀ q ∈ Set.Ico v t, (j.data x q).kind = .latent

/-- Bounded inward continuation of a genuine home member across
an arbitrary held segment or its latest activation. -/
def Step : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o X : ℤ} {a b u t : Time} {i : ℕ} {dye : Bool},
    RimTests j.A o X true a b → i < 120 →
    beginRim j.s a ≤ u → u+3206010*j.s.high ≤ t → t ≤ b →
    Tint.tinted j.A dye o ((ray j.s X true).place i) t →
    ∃ v, u ≤ v ∧ v ≤ t ∧ Tint.tinted j.A dye o ((ray j.s X true).place (i+1)) v ∧
      ∀ z ∈ Set.Icc v t, ¬Blocked (g:=g) j dye ((ray j.s X true).place i) z

end Barrier

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

