module

public import Gacs.Paper.Frontier.ReceiptLeaseCharges
public import Gacs.Paper.Frontier.ReceiptMark

/-! §18.1. An own-address exposure held for two lower dwells. Keep the actual leading switch and both of its one-dwell neighborhoods. No sampling grid. -/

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

def Own (z : Option Token) (i : ℤ) := ∃ p, z = some p ∧ p.home = i

structure Signal (A : Scene s S D) (axis : ℤ → ℤ) (takeAt : ℤ → S → Option Token)
    (hi : Time) (i : ℤ) (b : Time) : Prop where
  live : b ≤ hi
  begins : switch A.h (axis i) b
  owned : ∀ u, b ≤ u → u ≤ hi → u < b+2*A.M.P.lower → Own (lane A axis takeAt u i) i

variable {b : Time} {x : ℤ}

theorem shortBefore (r : MemberRun A x lo hi) (mark : switch A.h x b)
    (high : b ≤ hi) (call : PhysicalRead A x u b) (low : lo ≤ t)
    (near : b ≤ t+A.M.P.lower) (before : t < b) :
    A.h x t = A.h x u := by
  rcases le_total u t with h|h
  · exact call.held _ h before
  by_contra bad
  obtain ⟨v,right,vt,sw,_⟩ := firstExit r.ground.regular.right r.ground.regular.finite
    (x:=x) (P:=fun z => z = A.h x t) h rfl (Ne.symm bad)
  exact ((add_lt_add_left right A.M.P.lower).trans_le
    (r.separated_calls (low.trans right.le) (vt.trans_lt call.before) high sw mark)).not_ge near

theorem shortAfter (r : MemberRun A x lo hi) (mark : switch A.h x b) (low : lo ≤ b)
    (first : b ≤ v) (last : v ≤ hi) (near : v < b+A.M.P.lower) :
    A.h x v = A.h x b := by
  by_contra bad
  obtain ⟨z,after,vz,sw,_⟩ := firstExit r.ground.regular.right r.ground.regular.finite
    (x:=x) (P:=fun y => y = A.h x b) first rfl bad
  exact near.not_ge ((r.separated_calls low after (vz.trans last) mark sw).trans vz)

theorem earlyEnough (A : Scene s S D) (ratio : 2*A.M.P.upper ≤ 3*A.M.P.lower) :
    A.M.P.upper + A.M.P.lower/16 < 2*A.M.P.lower := by
  have d : (0:ℝ) < (A.M.P.lower:ℝ) := A.M.P.pos
  have p : 2*(A.M.P.upper:ℝ) ≤ 3*(A.M.P.lower:ℝ) := by exact_mod_cast ratio
  have m : (A.M.P.upper:ℝ) + (A.M.P.lower:ℝ)/16 < 2*(A.M.P.lower:ℝ) := by linarith
  exact_mod_cast m

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


