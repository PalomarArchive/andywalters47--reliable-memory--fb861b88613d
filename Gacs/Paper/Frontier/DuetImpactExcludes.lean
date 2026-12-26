module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactAfter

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

/-- A high witness anywhere on the post-strike row excludes
an earlier member at a distance priced by the physical path.
We use both the exact local price and the full-width bound. -/
theorem oldExcludes (r : MachineStage g)
    (cover : PaidRow (g:=g) r o a t)
    (base : Twelve.colony x (atCell r.A ⟨x,t⟩).toHead = o)
    (stock : Mature (atCell r.A ⟨x,t⟩) (15000000*r.s.Q))
    (past : a+r.s.high < u)
    (mem : belonging r.A o y u)
    (wait : u+oldLag r.s r.s.Q ≤ t ∨
      (u+57031*r.s.high ≤ t ∧ |y-x| ≤ 107*(r.s.B:ℤ))) : False := by
  obtain ⟨k,dest,rfl⟩ := Cradle.Splice.spot mem
  let m := 15000000*r.s.Q
  have loss : m ≤ 15000000*r.s.Q := le_rfl
  let f := Locus.residue r.A x t
  have here : innerAddr r.s f := (located x _).1
  obtain ⟨i,j,e⟩ := signed_reach f k
  have path : Locus.Approach r.A o x (Nineteen.place r.s o k) t j i := by
    refine ⟨base,?_,?_⟩
    · have init : x-f*r.s.B = o := base
      unfold Nineteen.place
      rw [← e,←init]
      ring
    change innerAddr r.s (f+(i:ℤ)*sign j)
    rw [e]
    unfold innerAddr
    omega
  have size : i ≤ r.s.Q := by
    unfold innerAddr at here
    cases j <;> simp [sign] at e <;> omega
  have inspected : Sight r.A (Nineteen.place r.s o k) j i a t := by
    intro n low
    have inside : innerAddr r.s ((k:ℤ)-(n:ℤ)*sign j) := by
      unfold innerAddr at here ⊢
      cases j <;> simp [sign] at e ⊢ <;> omega
    have z := cover.site inside
    rw [sub_mul,←add_sub_assoc] at z
    exact z
  have room : m+1203*i+15000000*r.s.Q ≤ lossJ r.s := by
    unfold lossJ budgetJ
    rw [show attribUnits = 846302829 by decide]
    omega
  have date : u+oldLag r.s i ≤ t := by
    rcases wait with full|⟨short,close⟩
    · exact le_trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) zero_le) _) full
    have dist : i ≤ 107 := by
      have pos : (0:ℤ) < r.s.B := by exact_mod_cast (limits r.s).2.1
      change |Nineteen.place r.s o k - x| ≤ _ at close
      rw [show Nineteen.place r.s o k = x + (i:ℤ)*sign j*r.s.B from path.reach,add_sub_cancel_left] at close
      have mul := le_of_mul_le_mul_right (by rwa [abs_mul,abs_of_pos pos] at close :
        |(i:ℤ)*sign j| *(r.s.B:ℤ) ≤ 107*(r.s.B:ℤ)) pos
      cases j <;> simp [sign] at mul <;> omega
    have charge : oldLag r.s i ≤ 57031*r.s.high := by
      unfold oldLag
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i*533 ≤ 57031 by omega)) zero_le
    exact (add_le_add_right charge _).trans short
  have bank := Cradle.Splice.bank (Cradle.Splice.fixed r) (r.table (Sprout.funds r))
    r.orders (realClock r) (actualPurge r) inspected cover.span path stock room past date le_rfl
  exact (bank.1 u past le_rfl).1.former mem.2
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

