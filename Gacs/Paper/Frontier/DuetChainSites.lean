module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetChainChange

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

abbrev onRow (j : MachineStage g) (o : ℤ) (i : ℕ) (t : Time) :=
  belonging j.A o (siteAt (g:=g) j o i) t
abbrev locked (j : MachineStage g) (o : ℤ) (i : ℕ) (a t : Time) :=
  firm (g:=g) j o (siteAt (g:=g) j o i) true a t

theorem east (j : MachineStage g) (o : ℤ) (i : ℕ) :
    near j.A (siteAt (g:=g) j o i) true = siteAt (g:=g) j o (i+1) := by
  rw [offsetPitch]
  simp only [siteAt,pitch,Nineteen.place,slot,sign,ite_true,Nat.cast_add,Nat.cast_one]
  ring

theorem west (j : MachineStage g) (o : ℤ) (i : ℕ) :
    near j.A (siteAt (g:=g) j o (i+1)) false = siteAt (g:=g) j o i := by
  rw [←east]
  exact opposite_pitch j _ true

theorem reverse : firm (g:=g) j o (siteAt (g:=g) j o (i+1)) false a u ↔
    locked (g:=g) j o i a u := by
  constructor
  · intro h
    have r := h.flip
    rw [west] at r
    exact r
  intro h
  have r := firm.flip h
  rw [east] at r
  exact r

theorem pair (h : locked (g:=g) j o i a u) :
    onRow (g:=g) j o i u ∧ onRow (g:=g) j o (i+1) u :=
  ⟨firm.here h,(reverse.mpr h).here⟩

theorem memHole : i ∈ holes (g:=g) j o t ↔ i ≤ 128 ∧ ¬onRow (g:=g) j o i t := by
  rw [holes,Finset.mem_filter,Finset.mem_range]
  exact and_congr_left' Nat.lt_succ_iff

theorem memLink : i ∈ edges (g:=g) j o a t ↔ i < 128 ∧ locked (g:=g) j o i a t := by
  rw [edges,Finset.mem_filter,Finset.mem_range]

theorem continueEdge (P : Panel (g:=g) j o a b)
    (uv : u ≤ v) (vb : v ≤ b) (ok : i < 128)
    (lock : locked (g:=g) j o i a u)
    (l : ∀ z ∈ Set.Icc u v, onRow (g:=g) j o i z)
    (r : ∀ z ∈ Set.Icc u v, onRow (g:=g) j o (i+1) z) :
    locked (g:=g) j o i a v :=
  firm.extend lock (P.lane _ ok.le) (by rw [east];exact P.lane _ ok) uv vb l
    (by rw [east];exact r)

end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

