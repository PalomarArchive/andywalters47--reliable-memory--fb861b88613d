module

public import Gacs.Paper.Frontier.DuetSpentGoal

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

theorem webChecks (dry : Dry (g:=g) j o t) (after : 4*j.s.high ≤ a)
    (short : b ≤ a+4000000000*j.s.high) (endAt : b ≤ t) :
    j.watchedRow o a b := by
  obtain ⟨u,eu⟩ := exists_add_of_le after
  let l := u+2*j.s.high
  have sum : l+2*j.s.high = a := by unfold l;rw [eu];ring
  have old : 2*j.s.high ≤ l := le_add_self
  have span : b ≤ l+reachSpan j.s := by
    apply short.trans
    rw [←sum,add_assoc,←add_mul]
    unfold reachSpan
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 2+4000000000 ≤ 10000000*j.s.Q by have := reach_modulus j.s;omega))
      zero_le) _
  intro i left
  refine ⟨(mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 4) zero_le).trans after,?_⟩
  intro y near v order last
  have small : |y-pitch j o i| ≤ (j.s.B:ℤ) := by
    rcases near with rfl|⟨r,rfl⟩
    · change |pitch j o i - pitch j o i| ≤ _;simp
    change |Ten.shift (pitch j o i) r j.s.B - pitch j o i| ≤ _
    cases r <;> simp [Ten.shift]
  have date : l < v+j.s.high := by
    change a < v+3*j.s.high at order
    rw [←sum,show v+3*j.s.high = v+j.s.high+2*j.s.high by ring] at order
    exact lt_of_add_lt_add_right order
  exact strip_test (r:=j.r) (c:=j.c) (M:=j.M) rfl rfl rfl
    (dry _ endAt i left) old span (y:=pitch j o i) (by simp) small date last

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

