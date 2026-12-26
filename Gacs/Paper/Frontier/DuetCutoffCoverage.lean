module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetStockEmpty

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


/-- The recovery and age arguments need only windows starting
after their chosen cutoff. This separates use of true initial
conditions from the absence of later damage. -/
structure Coverage (j : MachineStage g) (o : ℤ) (a t : Time) : Prop where
  paid : ∀ {u v}, a ≤ u → v ≤ t → 2*j.s.high ≤ u →
    v ≤ u+reachSpan j.s → PaidRow (g:=g) j o u v
  front : ∀ {u v}, a ≤ u → v ≤ t → 4*j.s.high ≤ u →
    v ≤ u+4000000000*j.s.high → j.watchedRow o u v

theorem Coverage.later (area : Coverage (g:=g) j o a t) (start : a ≤ u) :
    Coverage (g:=g) j o u t :=
  ⟨fun l => area.paid (start.trans l),fun l => area.front (start.trans l)⟩

theorem coverage (dry : Dry (g:=g) j o t) : Coverage (g:=g) j o a t := by
  constructor
  · intro u v _ endAt floor span
    refine ⟨floor,span,?_⟩
    intro i site x near
    have area : Search j.s j.L j.h (pitch j o i) u v := ⟨dry v endAt i site,floor,span⟩
    exact ⟨strip_scan (r:=j.r) (c:=j.c) (M:=j.M) rfl rfl rfl rfl
      j.ground area.dry floor span _ near,fun y r => j.see area near r.1 r.2⟩
  exact fun _ last floor short => webChecks dry floor short last



theorem surveyOfCoverage (dry : Coverage (g:=g) j o u t)
    (floor : 4*j.s.high ≤ u) (spent : Spent (g:=g) j o u t)
    (site : n < j.s.Q)
    (side : sector j.s o (pitch j o n) D) :
    Slices j.A o (pitch j o n) D u t := by
  intro a v early order done short
  have start : 2*j.s.high ≤ a :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans
      (floor.trans early)
  have span : v ≤ a+reachSpan j.s := by
    refine short.trans (add_le_add_right ?_ _)
    unfold reachSpan
    apply mul_le_mul_of_nonneg_right _ zero_le
    exact_mod_cast (show 11000000000 ≤ 10000000*j.s.Q by have := reach_modulus j.s; omega)
  have area := dry.paid early done start span
  have near (i : ℕ) (hi : i ≤ 120) :
      25*|(Locus.ray j.s (pitch j o n) D).place i - pitch j o n| ≤ (j.s.next.B:ℤ) := by
    simp only [Locus.ray,add_sub_cancel_left,abs_mul,abs_of_nonneg (Int.natCast_nonneg i),abs_of_nonneg (Int.natCast_nonneg j.s.B)]
    have one : |sign D| = 1 := by cases D <;> decide
    rw [one,mul_one,(limits j.s).1,Nat.cast_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by have := reach_modulus j.s;omega) (by positivity)
  refine ⟨side,order,short,?_,?_,?_⟩
  · exact fun i hi => (area.check n site _ (near i hi)).1
  · exact fun i hi => (area.check n site _ (near i hi)).2
  intro i _ z range y home
  exact spent z ⟨early.trans (le_self_add.trans range.1),range.2.trans done⟩ y home

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

