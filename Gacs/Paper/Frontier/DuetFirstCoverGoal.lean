module

public import Gacs.Paper.Frontier.DuetLetters
public import Gacs.Paper.Frontier.CurtainSpace
public import Gacs.Paper.Frontier.DuetRetention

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

/-- One fixed mask for every physical read in the entire early history.
An impact while the three votes run is allowed. -/
def FirstShield (j : MachineStage g) (o : ℤ) (t : Time) (m : Fin 2 → ℕ) :=
  m 0 = 0 ∧ ∀ f : Scalar.Symbols j.s, Twenty.outside m f.val →
    ∀ k : Scalar.Bits j.s (Ribbon.receiver305 g).degree,
      let i := Caller.offset j.s f k
      Stage.inside j.s i Curtain.radius ∧
        j.cleanStrip o i Curtain.radius 0 t

def FirstCover : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {t : Time},
    j.startCapture o t → ∃ m, FirstShield (g:=g) j o t m

/-- A clean issuer strip supplies an undisturbed old ballot. The physical
memory condition only concerns possible subsequent utility exposures,
at the very same pitches. -/
def Delivered (j : MachineStage g) (o : ℤ) (t : Time) (m : Fin 2 → ℕ) (dye : Bool) :=
  let A := Ribbon.receiver305 g
  ∃ u w physical, Studio j o u w physical ∧ inkAt j o w = dye ∧ Cradle.Glass.Two (a:=A) j o u w ∧
    w ≤ t ∧ t ≤ w+reachSpan j.s ∧
    ∀ f : Scalar.Symbols j.s, Twenty.outside m f.val →
      ∀ k : Scalar.Bits j.s A.degree,
        let i := Caller.offset j.s f k
        Watch (a:=A) j o i w t ∧ Sheltered (a:=A) j o (pitch j o i) w t

def FirstDelivered : Prop :=
  ∀ {g : Goal} (j : MachineStage g) {o : ℤ} {t : Time} {m : Fin 2 → ℕ} {d : Bool},
    FirstShield (g:=g) j o t m → Delivered (g:=g) j o t m d → Letters (g:=g) j o t d m

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

