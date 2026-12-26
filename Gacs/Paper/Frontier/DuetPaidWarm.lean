module

public import Gacs.Paper.Frontier.DuetPaidSheet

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
theorem paidWarm {r : MachineStage g} (funds : funded r.s) (cover : PaidRow (g:=g) r o a t) (i : ℕ) (site : i < r.s.Q)
    (old : Mature (atCell r.A ⟨pitch r o i,t⟩) (768*r.s.Q))
    (past : a+r.s.high < u) (fee : u+oldLag r.s r.s.Q = t) :
    r.s.U-1 ≤ posAge r (pitch r o i) u + 1569*r.s.Q := by
  let y := pitch r o i
  obtain ⟨c,faces⟩ := cover.site (l:=i) (by unfold innerAddr;omega)
  
  have max := (stages r.s).1
  have cost : 768*r.s.Q ≤ lossJ r.s := by
    unfold lossJ budgetJ
    rw [show attribUnits=846302829 by decide]
    omega
  have stable := c.old_unbroken (r.table funds) r.orders cover.span old cost
  have order : u ≤ t := le_self_add.trans fee.le
  obtain ⟨h⟩ := c.lifetime (z':=⟨y,t⟩) order
    (fun w l => c.old_live stable (past.trans_le l.1) l.2 (r.table funds) old.live)
    past le_rfl (faces u ⟨le_self_add.trans past.le,order⟩) cover.span
  have pay : h.n ≤ 801*r.s.Q := by
    have q := h.elapsed.trans (add_le_add_left fee.ge r.s.high)
    rw [add_assoc] at q
    have right : (h.n:Time)*r.s.low ≤ (534*r.s.Q:Time)*r.s.high := by
      apply (le_of_add_le_add_left q).trans
      rw [oldLag,← mul_assoc,← add_one_mul]
      apply mul_le_mul_of_nonneg_right _ zero_le
      have small : r.s.Q * 533 + 1 ≤ 534*r.s.Q := by omega
      exact_mod_cast small
    apply (Nat.cast_le (α:=Time)).mp
    apply le_of_mul_le_mul_right _ (limits r.s).2.2.1
    apply le_of_mul_le_mul_left _ (show (0:Time)<2 by norm_num)
    calc
      _ ≤ 2*(534*(r.s.Q:Time)*r.s.high) := mul_le_mul_of_nonneg_left right zero_le
      _ = 534*(r.s.Q:Time)*(2*r.s.high) := by ring
      _ ≤ 534*(r.s.Q:Time)*(3*r.s.low) :=
        mul_le_mul_of_nonneg_left (limits r.s).2.2.2.2 zero_le
      _ = _ := by push_cast;ring
  have h₀ := (h.older_role (r.table funds) old).age
  exact h₀.trans (Nat.add_le_add_left (show 768*r.s.Q+h.n ≤ 1569*r.s.Q by omega) _)


end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

