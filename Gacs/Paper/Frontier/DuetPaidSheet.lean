module

public import Gacs.Paper.Frontier.DuetPaidSites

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

theorem paidSheet :
  ∀ (r : MachineStage g) {o x : ℤ} {a t u : Time}
    {m : ℕ}, funded r.s → PaidRow (g:=g) r o a t →
    Twelve.colony x (atCell r.A ⟨x,t⟩).toHead = o →
    Mature (atCell r.A ⟨x,t⟩) m → m ≤ 1000000*r.s.Q →
    a+r.s.high < u → u+oldLag r.s r.s.Q ≤ t →
    ∀ k < r.s.Q, Dye r.A (Nineteen.place r.s o k) o a u (atCell r.A ⟨x,t⟩).color := by
  intro r o x a t u m funds cover base stock loss past wait k dest
  let f := Seventeen.Locus.residue r.A x t
  have here : innerAddr r.s f := (located x _).1
  obtain ⟨i,j,e⟩ := signed_reach f k
  have path : Seventeen.Locus.Approach r.A o x (Nineteen.place r.s o k) t j i := by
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
  have charge : oldLag r.s i ≤ oldLag r.s r.s.Q :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) zero_le
  exact Cradle.Splice.bank (Cradle.Splice.fixed r) (r.table funds) r.orders (realClock r) (actualPurge r) inspected
    cover.span path stock room past ((add_le_add_right charge _).trans wait) le_rfl

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

