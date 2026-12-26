module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactSlices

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

theorem oneHigh (j : MachineStage g) : 1 ≤ j.s.high := by
  unfold Level.high
  exact_mod_cast (show 1 ≤ Eleven.upper j.s.plan.R j.s.n from
    (scales_pos j.s.plan.large j.s.n).2.2)

/-- Starting with a blank tape, a permanent gap at every
late date in the protected strip would force a member before
even the first arrival is possible. -/
theorem high_exists (init : j.startBirth) (birth : j.startNear o t)
    (cap : captures j.r j.h o t) (hit : hitAt j.s j.L j.h o 0 false y z) :
    ∃ v ∈ Set.Icc (5000001*j.s.high) t, ∃ i, Safe (g:=g) j o t i ∧
      ∃ n, Stage.around i 700 n ∧ stocked (g:=g) j o v n := by
  obtain ⟨i,zone,dry⟩ := refuge birth hit
  have late := firstLag init birth cap
  have cost : 5000001*j.s.high + 4000000000*j.s.high ≤ reachSpan j.s := by
    unfold reachSpan
    rw [←add_mul]
    apply mul_le_mul_of_nonneg_right _ zero_le
    have size : (44100:Time) ≤ j.s.Q := by exact_mod_cast reach_modulus j.s
    rify at size ⊢;linarith only [size]
  by_contra no
  obtain ⟨v,vt,_,short,mem⟩ := zone.early cap
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le) ((le_self_add.trans cost).trans late.le)
    (fun n near v date st => no ⟨v,date,i,zone,n,near,st⟩)
  exact (captureLag (y:=o) init (dry _ vt) mem.2 (fun _ _ => mem)).not_ge
    (short.trans cost)

/-- The grid representation attains a genuine latest date
even when the observers are selected from many strips. -/
theorem last : Last := by
  intro g j o y t z init birth cap hit
  let P (k : ℕ) := ∃ i, Safe (g:=g) j o t i ∧
    ∃ n, Stage.around i 700 n ∧ stocked (g:=g) j o (k:Time) n
  have down (v : Time) (i n : ℕ) (zone : Safe (g:=g) j o t i)
      (near : Stage.around i 700 n) (old : stocked (g:=g) j o v n) : P ⌊v⌋₊ := by
    have eq : atCell j.A ⟨pitch j o n,v⟩ = atCell j.A ⟨pitch j o n,(⌊v⌋₊:Time)⟩ :=
      congrArg (fun c => (j.cell c).2.core.val) (j.gridline _ v)
    refine ⟨i,zone,n,near,?_⟩
    unfold stocked at old ⊢
    dsimp only at old ⊢
    rwa [←eq]
  obtain ⟨v,date,i,zone,n,near,old⟩ := high_exists init birth cap hit
  let k := Nat.findGreatest P ⌊t⌋₊
  have atK : P k := Nat.findGreatest_spec (P:=P) (Nat.floor_mono date.2) (down v i n zone near old)
  obtain ⟨i',site,n',close,ok⟩ := atK
  have kt : (k:Time) ≤ t :=
    (Nat.cast_le.mpr (Nat.findGreatest_le (P:=P) _)).trans (Nat.floor_le zero_le)
  refine ⟨k,i',n',kt,site,close,ok,?_⟩
  intro l valid m around v range st
  have top : ⌊v⌋₊ ≤ k := Nat.le_findGreatest (Nat.floor_mono range.2)
    (down _ _ _ valid around st)
  exact (lt_of_add_lt_add_right (range.1.trans_lt (Nat.lt_floor_add_one v))).not_ge
    (Nat.cast_le.mpr top)
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

