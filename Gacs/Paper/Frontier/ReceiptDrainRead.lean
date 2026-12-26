module

public import Gacs.Paper.Frontier.ReceiptBroke
public import Gacs.Paper.Uniform.LiveDrainEdit

/-! §18.1. Physical observation dates for the disabled posting window. Even the final value visible between switches has a recent real source. No early observation requirement. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Live.Mail Live.Mail.Drain
namespace ClearLine
variable {s : Level} {S D : Type} {A : Scene s S D} {lo hi u v t : Time}
  {axis : ℤ → ℤ} {takeAt : ℤ → S → Option Token}
  {p : Token} {q i : ℤ}

theorem latestCall {x : ℤ} (r : MemberRun A x lo hi)
    (late : lo+2*A.M.P.upper ≤ t) (last : t ≤ hi) :
    ∃ u v, lo ≤ u ∧ t < u+2*A.M.P.upper ∧ v ≤ t ∧
      PhysicalRead A x u v ∧ A.h x t = A.h x v := by
  rw [two_mul,←add_assoc] at late
  have whole := (le_self_add.trans late : lo+A.M.P.upper ≤ t)
  have up' : up A.M A.h x t :=
    fun w h e => r.run.occupied _ (le_of_add_le_add_right (whole.trans e)) (h.trans last)
  have ob' : observed A.M A.h x t :=
    fun w h e => r.run.checks _ (le_of_add_le_add_right (whole.trans e.le)) (h.trans last)
  obtain ⟨w,h,e,c⟩ := last_switch r.run.passed up' ob' (le_add_self.trans whole)
  obtain ⟨v,vt,sw,held,top⟩ := Thirteen.latest r.ground.regular.right r.ground.regular.finite x t
  have recent := e.trans_le (add_le_add_left (top w h c) _)
  have low := lt_of_add_lt_add_right (late.trans_lt recent)
  obtain ⟨u,read⟩ := r.read_switch (le_self_add.trans_lt low) (vt.trans last) sw
  exact ⟨u,v,(lt_of_add_lt_add_right (low.trans read.short)).le,
    by rw [two_mul,←add_assoc];exact recent.trans (add_lt_add_left read.short _),vt,read,held⟩
end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

