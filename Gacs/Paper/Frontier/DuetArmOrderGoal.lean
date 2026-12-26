module

public import Gacs.Paper.Frontier.DuetFromSettled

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

/-- A last formation on one growth arm. Address means the actual
address field of the cell, not its within-colony residue. The data
allow an intervening channel of the same orientation. -/
structure FaceRun (j : MachineStage g) (o : ℤ) (w : Time) (D : Bool) : Prop where
  line : ∀ k < j.s.Q,
    let c := atCell j.A ⟨pitch j o k,w⟩
    c.addr.val = (k:ℤ)+sign D*j.s.Q ∧ (c.kind = .growth D ∨ c.kind = .channel D)
  tip : ∃ k < j.s.Q, Twelve.endAddr j.s D = k ∧ (j.data (pitch j o k) w).kind = .growth D
  linked : ∀ k, k+1 < j.s.Q →
    ∃ v ≤ w, w ≤ v+266*j.s.high ∧
      siblings (atCell j.A ⟨pitch j o k,v⟩) (atCell j.A ⟨pitch j o (k+1),v⟩) true

def ArmOrder : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o x : ℤ} {a w t b u : Time} {d D : Bool},
    Dry (g:=g) j o t → LastOwner (g:=g) j o x b t → 2*j.s.high ≤ a →
    a+267*j.s.high < w → w+1033*(j.s.Q:Time)*j.s.high = b →
    b = a+1200*(j.s.Q:Time)*j.s.high → Cradle.Splice.Voted j o a w d →
    u+500*(j.s.Q:Time)*j.s.high = b → (j.data x u).kind = .growth D →
    Twelve.colony x (atCell j.A ⟨x,u⟩).toHead = o →
    Mature (atCell j.A ⟨x,u⟩) (768*j.s.Q) → FaceRun (g:=g) j o w D

def ArmWindow : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o x : ℤ} {a w t b u : Time} {d D : Bool},
    j.startBirth → j.startNear o t → captures j.r j.h o t → NoHit (g:=g) j o →
    LastOwner (g:=g) j o x b t → 2*j.s.high ≤ a →
    a+267*j.s.high < w → w+1033*(j.s.Q:Time)*j.s.high = b →
    b = a+1200*(j.s.Q:Time)*j.s.high → Cradle.Splice.Voted j o a w d →
    u+500*(j.s.Q:Time)*j.s.high = b → (j.data x u).kind = .growth D →
    Twelve.colony x (atCell j.A ⟨x,u⟩).toHead = o →
    Mature (atCell j.A ⟨x,u⟩) (768*j.s.Q) → FaceRun (g:=g) j o w D →
    w+(j.s.compute:Time)*j.s.low ≤ t →
      ∃ v, b ≤ v ∧ v ≤ t ∧ v < w+(j.s.compute:Time)*j.s.low ∧
        candidate j.r j.h o v ∧ patient j.r j.h o v

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

