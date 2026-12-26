module

public import Gacs.Paper.Frontier.DuetLongForeign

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

def LongGerm : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {i : ℕ} {a w t : Time},
    Edition (g:=g) j o i a w t →
    ∀ v ∈ Set.Icc w t, let x := pitch j o i
      let c := j.data x v
      c.kind = .germ → j.s.process ≤ posAge j x v →
      posAge j x v < j.s.process + Start.LiftSlot.elapsed ⟨j.s,c.core.val.addr.val,305⟩ → False

def LongShelter : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o x : ℤ} {a w t b : Time} {d : Bool}
      {mask : Fin 2 → ℕ}, FirstShield (g:=g) j o t mask → Dry (g:=g) j o t →
    LastOwner (g:=g) j o x b t → cohort j.r j.h o t →
    2*j.s.high ≤ a → a+267*j.s.high < w → w+1033*(j.s.Q:Time)*j.s.high = b →
    b = a+1200*(j.s.Q:Time)*j.s.high → Cradle.Splice.Voted j o a w d →
    Shelters (g:=g) j o w t mask

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

