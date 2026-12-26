module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactGoal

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

/-- One of two widely separated left-side searches stays
disjoint from every direct hit in the observed island. -/
theorem far (j : MachineStage g) (o y : ℤ) :
    ∃ i, Stage.inside j.s i 5000 ∧ (i:ℤ)+700 < center j.s ∧
    ∀ l, 100*|l-pitch j o i| ≤ 9*(j.s.next.B:ℤ) → ¬ |y-l| < 12*(j.s.B:ℤ) := by
  let m := j.s.Q/10
  have size := stockWidth j
  by_contra! h
  obtain ⟨l,left,one⟩ := h m (by unfold Stage.inside m;omega) (by unfold Twelve.center m;omega)
  obtain ⟨r,right,two⟩ := h (4*m)
    (by unfold Stage.inside m;omega) (by unfold Twelve.center m;omega)
  have spread : 18*(j.s.next.B:ℤ)+3000*(j.s.B:ℤ) ≤ 300*((m:ℤ)*j.s.B) := by
    rw [(limits j.s).1,Nat.cast_mul,←mul_assoc,←add_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold m;omega) (by positivity)
  have L := (mul_le_mul_of_nonneg_left (le_abs_self _) (by decide : (0:ℤ) ≤ 100)).trans left
  have R := (mul_le_mul_of_nonneg_left (neg_le_abs _) (by decide : (0:ℤ) ≤ 100)).trans right
  have a := (abs_lt.mp one).2
  have b := (abs_lt.mp two).1
  unfold pitch Nineteen.place at L R
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at R
  omega

theorem refuge (birth : j.startNear o t) (hit : hitAt j.s j.L j.h o 0 false y z) :
    ∃ i, Safe (g:=g) j o t i ∧
      ∀ v ≤ t, deepPast j.s j.L j.h (pitch j o i) v := by
  have guard := birth.2
  obtain ⟨i,cut,side,away⟩ := far j o y
  have on : i < j.s.Q := by unfold Stage.inside at cut;omega
  have dry (v : Time) (last : v ≤ t) : deepPast j.s j.L j.h (pitch j o i) v := by
    intro x near p time _ bad
    have other := birthSide birth last on near time bad
    refine away _ near (Twenty.grouped j.r j.h guard hit other ?_).1
    have l := Ten.in_I.mp hit.1
    have r := Ten.in_I.mp other.1
    simp only [Bool.false_eq_true,ite_false] at l r
    change |y-x| < 4*(j.s.next.B:ℤ)
    rw [abs_lt];omega
  refine ⟨i,⟨cut,side,?_⟩,dry⟩
  intro k local' v date
  apply Fourteen.cover
  rintro u past cost ⟨l,band,hurt⟩
  have width : 10000000*(j.s.B:ℤ) ≤ (j.s.next.B:ℤ) := by
    rw [(limits j.s).1]
    exact_mod_cast Nat.mul_le_mul_right j.s.B
      (show 10000000 ≤ j.s.Q by have := stockWidth j;omega)
  have gap : |pitch j o k-pitch j o i| ≤ 5000*(j.s.B:ℤ) := by
    rw [show pitch j o k-pitch j o i = ((k:ℤ)-i)*j.s.B from by
      unfold pitch Nineteen.place;ring,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ j.s.B)]
    exact mul_le_mul_of_nonneg_right (by rw [abs_le];unfold Stage.around at local';omega) (by positivity)
  have dist : 100*|l-pitch j o i| ≤ 9*(j.s.next.B:ℤ) := by
    change l ∈ Ten.I j.s.B (pitch j o k) true at band
    have bnd := Ten.in_I.mp band
    simp only [ite_true] at bnd
    rw [abs_le] at gap
    rcases le_total 0 (l-pitch j o i) with h|h
    · rw [abs_of_nonneg h];omega
    rw [abs_of_nonpos h];omega
  have up : 4*j.s.high ≤ attribSpan j.s :=
    le_trans ((mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 6) zero_le).trans
      le_add_self) (inside_full j.s)
  exact dry _ date.2 l dist u cost (past.trans_le (add_le_add_right up _)) hurt

end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

