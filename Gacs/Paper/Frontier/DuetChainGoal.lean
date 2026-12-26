module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetAnchorBoth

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

/-- A grant whose issuing member has kept its place through this observation. -/
def grantEdge (j : MachineStage g) (o x : ℤ) (D : Bool) (a t : Time) :=
  ∃ u w, Taken j.A x (startRim j.s a) t o u w D ∧
    ∀ q ∈ Set.Icc u t, belonging j.A o (near j.A x D) q

/-- Only count an edge when either both members have matured,
or the actual grant opening accounts for both pending reads. -/
def firm (j : MachineStage g) (o x : ℤ) (D : Bool) (a t : Time) :=
  (j.contact x D t ∧ ∃ w, a ≤ w ∧ w+100*j.s.high ≤ t ∧
    (∀ q ∈ Set.Icc w t, belonging j.A o x q) ∧
    (∀ q ∈ Set.Icc w t, belonging j.A o (near j.A x D) q)) ∨
  grantEdge (g:=g) j o x D a t ∨ grantEdge (g:=g) j o (near j.A x D) (!D) a t

def slot (s : Level) (m : ℕ) := (Twelve.center s).toNat-64+m
def siteAt (j : MachineStage g) (o : ℤ) (m : ℕ) := pitch j o (slot j.s m)
def edges (j : MachineStage g) (o : ℤ) (a t : Time) :=
  (Finset.range 128).filter (fun m => firm (g:=g) j o (siteAt (g:=g) j o m) true a t)
def holes (j : MachineStage g) (o : ℤ) (t : Time) :=
  (Finset.range 129).filter (fun m => ¬belonging j.A o (siteAt (g:=g) j o m) t)
def score (j : MachineStage g) (o : ℤ) (a t : Time) :=
  (holes (g:=g) j o t).card + (edges (g:=g) j o a t).card

structure Panel (j : MachineStage g) (o : ℤ) (a b : Time) : Prop where
  lane : ∀ i ≤ 128, Lane (g:=g) j o (siteAt (g:=g) j o i) a b
  ends : ∀ v ∈ Set.Icc (a+6600000000*j.s.high) b, ∀ i, i = 0 ∨ i = 128 →
    belonging j.A o (siteAt (g:=g) j o i) v

/-- The local condition on an interval on which the score has not
increased. An existing component cannot pick up an independent one. -/
def flat (j : MachineStage g) (o : ℤ) (a b u v : Time) :=
  ∀ w ∈ Set.Icc u v, score (g:=g) j o a w = score (g:=g) j o a u ∧ w ≤ b

def Count : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {a b u v : Time},
    Panel (g:=g) j o a b → a+6600000000*j.s.high ≤ u → u ≤ v → v ≤ b →
    score (g:=g) j o a u ≤ score (g:=g) j o a v

/-- A genuine new link on a level part of the count, with both
endpoints retained, must already have been counted. -/
def NoMerge : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {a b u v : Time} {m : ℕ},
    Panel (g:=g) j o a b → a+6600000000*j.s.high ≤ u → u ≤ v → v ≤ b →
    score (g:=g) j o a v = score (g:=g) j o a u → m < 128 →
    (∀ z ∈ Set.Icc u v, belonging j.A o (siteAt (g:=g) j o m) z) →
    (∀ z ∈ Set.Icc u v, belonging j.A o (siteAt (g:=g) j o (m+1)) z) →
    firm (g:=g) j o (siteAt (g:=g) j o m) true a v →
    firm (g:=g) j o (siteAt (g:=g) j o m) true a u

/-- A fixed boundary life with no new mergers forces a linked
neighbor on the first date, spending a single short grant history. -/
def WallStep : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {a b u v : Time} {m : ℕ} {D : Bool},
    Panel (g:=g) j o a b → a+6600000000*j.s.high ≤ u →
    u+145000000*j.s.high ≤ v → flat (g:=g) j o a b u v →
    m ≤ 128 → (if D then m < 128 else 0 < m) →
    (∀ z ∈ Set.Icc u v, belonging j.A o (siteAt (g:=g) j o m) z) →
    firm (g:=g) j o (siteAt (g:=g) j o m) D a u

end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

