module

public import Gacs.Paper.Frontier.DuetThroughColumn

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

variable {y : ℤ}
/-- Pay the backward transport only across the small physical gap.
The left or right end is allowed to lie inside the strike. -/
theorem shortAcross (birth : j.startNear o t) (hit : hitAt j.s j.L j.h o 0 false y z)
    (floor : 2*j.s.high ≤ a) (span : t ≤ a+reachSpan j.s)
    (stop : b+20*j.s.high ≤ z) (last : b ≤ t)
    (past : a+j.s.high < u) (wait : u+31980*j.s.high ≤ b)
    (k : ℕ) (dest : k < j.s.Q) (l : ℕ) (site : l < j.s.Q) (fwd : l ≤ k+60) (rev : k ≤ l+60)
    (base : Twelve.colony (pitch j o l) (atCell j.A ⟨pitch j o l,b⟩).toHead = o)
    (stock : Mature (atCell j.A ⟨pitch j o l,b⟩) (15002496*j.s.Q)) :
    Cradle.Splice.Dye j.A (pitch j o k) o a u (atCell j.A ⟨pitch j o l,b⟩).color := by
  have funds := Gap15.affordable (s:=j.s) (room_of_width j.s (Assembly.receiver.room g))
  let x := pitch j o l
  have here : Seventeen.Locus.residue j.A x b = (l:ℤ) := by
    let f := Seventeen.Locus.residue j.A x b
    have eq : o+(l:ℤ)*j.s.B-f*j.s.B = o := base
    have nz : (j.s.B:ℤ) ≠ 0 := by exact_mod_cast (limits j.s).2.1.ne'
    apply mul_right_cancel₀ nz
    change f*(j.s.B:ℤ) = (l:ℤ)*j.s.B
    linarith only [eq]
  obtain ⟨i,dir,step⟩ := signed_reach (l:ℤ) k
  have path : Seventeen.Locus.Approach j.A o x (pitch j o k) b dir i := by
    refine ⟨base,?_,?_⟩
    · change (o+(k:ℤ)*j.s.B) = (o+(l:ℤ)*j.s.B)+(i:ℤ)*sign dir*j.s.B
      rw [←step]
      ring
    rw [here,step]
    change innerAddr j.s (k:ℤ)
    unfold innerAddr;omega
  have small : i ≤ 60 := by cases dir <;> simp [sign] at step <;> omega
  have inspected : Cradle.Splice.Sight j.A (pitch j o k) dir i a b := by
    intro n low
    let r := (k:ℤ)-(n:ℤ)*sign dir
    have interior : innerAddr j.s r := by
      unfold innerAddr r
      cases dir <;> simp [sign] at step ⊢ <;> omega
    have atR := sideColumn birth hit floor last r.toNat
      (by unfold innerAddr at interior; omega) (.inl stop)
    have eq : pitch j o r.toNat = pitch j o k - ((n:ℤ)*sign dir)*j.s.B := by
      unfold Cradle.Splice.pitch Nineteen.place
      rw [Int.toNat_of_nonneg interior.1]
      unfold r; ring
    rw [eq] at atR
    exact atR
  have room : 15002496*j.s.Q+1203*i+15000000*j.s.Q ≤ lossJ j.s := by
    have size := (stages j.s).1
    unfold lossJ budgetJ
    rw [show attribUnits = 846302829 by decide]
    omega
  have charge : oldLag j.s i ≤ 31980*j.s.high := by
    have count : (i:Time) ≤ 60 := by exact_mod_cast small
    unfold oldLag
    have cap : (i:Time)*533 ≤ 31980 := by
      exact le_trans (mul_le_mul_of_nonneg_right count zero_le) (by norm_num)
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right cap zero_le
  exact Cradle.Splice.bank (Cradle.Splice.fixed j) (j.table funds) j.orders (realClock j)
    (actualPurge j) inspected (last.trans span) path stock room past
    ((add_le_add_right charge _).trans wait) le_rfl

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

