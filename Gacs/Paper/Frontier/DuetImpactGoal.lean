module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetChainConnected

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


namespace Impact
open Seventeen.Locus
variable {O : ℤ} {D : Bool}

/-- A left-side observation band individually protected from
time zero. The set includes every nonsacrificial utility bit. -/
structure Safe (j : MachineStage g) (o : ℤ) (t : Time) (i : ℕ) : Prop where
  interior : Stage.inside j.s i 5000
  toward : (i:ℤ)+700 < center j.s
  strip : j.cleanStrip o i 5000 0 t

def stocked (j : MachineStage g) (o : ℤ) (q : Time) (n : ℕ) :=
  let y := pitch j o n
  Twelve.colony y (atCell j.A ⟨y,q⟩).toHead = o ∧
    Mature (atCell j.A ⟨y,q⟩) (15000000*j.s.Q)

structure Peak (j : MachineStage g) (o : ℤ) (t q : Time) (i n : ℕ) : Prop where
  date : q ≤ t
  zone : Safe (g:=g) j o t i
  within : Stage.around i 700 n
  stock : stocked (g:=g) j o q n
  last : ∀ k, Safe (g:=g) j o t k → ∀ l, Stage.around k 700 l →
    ∀ v ∈ Set.Icc (q+1) t, ¬stocked (g:=g) j o v l

/-- The final capture must have a high nonmember ancestor
inside at least one protected strip. The selected date is latest
over all such strips together. -/
def Last : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o y : ℤ} {t z : Time},
    j.startBirth → j.startNear o t → captures j.r j.h o t →
    hitAt j.s j.L j.h o 0 false y z →
    ∃ q i n, Peak (g:=g) j o t q i n

/-- A real last conversion. At a protected pitch near the
selected center, terminal membership requires a conversion
near the peak. A load-43 chain cannot cross the initial gap. -/
def Conversion : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {t q : Time} {i n : ℕ},
    j.startBirth → j.startNear o t → captures j.r j.h o t →
    Peak (g:=g) j o t q i n →
    ∃ m, Stage.around i 43 m ∧
      ∃ v ≤ t, v ≤ q+5000000000*j.s.high ∧ q ≤ v+1000000*j.s.high ∧
        (atCell j.A ⟨pitch j o m,v⟩).kind.live ∧
        (atCell j.A ⟨pitch j o m,v⟩).kind ≠ .member ∧
        (atCell j.A ⟨pitch j o m,v⟩).age.val = j.s.U-1 ∧
        Twelve.colony (pitch j o m) (atCell j.A ⟨pitch j o m,v⟩).toHead = o

end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

