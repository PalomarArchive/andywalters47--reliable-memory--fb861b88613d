module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetSpinePaid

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
namespace Zone
variable (R : Zone (g:=g) j o y D a b)
include R

/-- Once the outer pitch has exhibited this family, an inward member
of that family cannot find an earlier family outside it. So either
its port is open or it sees the greater load. -/
theorem seenOutside (limit : n ≤ 75) (warm : beginRim j.s a ≤ t)
    (order : u ≤ t) (done : t ≤ b)
    (early : Heir j.fields (ray j.s y D) o (startRim j.s a) i u n)
    (here : Heir j.fields (ray j.s y D) o (startRim j.s a) (i+1) t n) :
    anyExposed (rimRead j.fields (ray j.s y D) (i+1) t) ∨
      Fourteen.higher (rimRead j.fields (ray j.s y D) (i+1) t) := by
  have d := j.protocol (Sprout.funds j)
  have at₀ := here.current.2
  have h := here.distance.1.trans limit
  have eligible := (R.tests.geometry.inner (by omega) at₀).2 (Nat.succ_pos i)
  rcases pressure_or_bond j.fields at₀ eligible with e|⟨bond,read⟩
  · exact Or.inl e
  rw [R.tests.aheadAt] at bond read
  have act := R.tests.outer d.table h warm done at₀ bond
  obtain ⟨m,same⟩ := R.tests.classify d j.clearClock j.orders (by omega)
    ((geared j.s a).trans_le warm) done act
  have cooling := R.tests.nonrise j.clearClock
  have ord := (early.ordered d cooling same (by omega) order done).1
  obtain ⟨eq,high⟩ := (stacked d cooling here same limit done).resolve_left (not_lt_of_ge ord)
  subst m
  refine Or.inr ⟨!D,fun q => eligible (by
    have h := q.2
    rwa [show ((rimRead j.fields (ray j.s y D) (i+1) t).center).toHead =
      (atCell j.A ⟨(ray j.s y D).place (i+1),t⟩).toHead from
      congrArg (fun z => z.toCell.toHead) (j.fields.actor _)] at h),?_⟩
  unfold rimRead
  rw [read]
  exact high

end Zone

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

