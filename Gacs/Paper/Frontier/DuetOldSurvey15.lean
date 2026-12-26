module

public import Gacs.Paper.Frontier.DuetLatest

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

/-- The survey budget in §16 admits 15 million Q of earlier age
loss in the worn-stock test. We do not need to reconstruct colour. -/
theorem oldSurvey {p' : Design} {δ : ℝ} (r : Stage p' δ) {m : ℕ}
    (funds : funded r.s) (cover : Survey r o a t)
    (base : Twelve.colony x (atCell r.A ⟨x,t⟩).toHead = o)
    (stock : Mature (atCell r.A ⟨x,t⟩) m) (loss : m ≤ 15000000*r.s.Q)
    (past : a+r.s.high < u) (wait : u+oldLag r.s r.s.Q ≤ t) :
    ∀ k < r.s.Q, Dye r.A (Nineteen.place r.s o k) o a u (atCell r.A ⟨x,t⟩).color := by
  intro k dest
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
  have charge : oldLag r.s i ≤ oldLag r.s r.s.Q :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) zero_le
  exact Cradle.Splice.bank (Cradle.Splice.fixed r) (r.table funds) r.orders (realClock r) (actualPurge r) inspected
    (cover k dest).span path stock room past ((add_le_add_right charge _).trans wait) le_rfl

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

