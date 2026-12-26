module

public import Gacs.Paper.Frontier.ReceiptTransitRelief

/-! §18.4. Every quiet window with no new leading post contains a true pause at an acknowledged head. -/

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
local notation "L" => lane A axis takeAt
local notation "H" => A.M.P.upper
variable {w d : Time} (run : Service A axis takeAt lo hi q)
    (flame : Enabled A axis takeAt lo hi q)
    (cost : Charges A axis takeAt lo hi q)
    (size : 2 ≤ q) (start : lo ≤ w)
    (no : NoStart A axis takeAt w hi q)

theorem leaseSlack {q : ℤ} (size : 2 ≤ q) (h : Time) : h ≤ (q.toNat:Time)*h := by
  have f : (1:Time) ≤ q.toNat := by exact_mod_cast (show 1 ≤ q.toNat by omega)
  simpa using mul_le_mul_of_nonneg_right f (zero_le : (0:Time) ≤ h)

theorem costOf {i : ℤ} {p : Token} (home : 0 ≤ p.home)
    (near : i ≤ q) (h : Time) :
    (distance q i p:Time)*(5*h) ≤ 15*(q.toNat:Time)*h := by
  have small : distance q i p ≤ 3*q.toNat := by unfold distance;omega
  calc
    _ ≤ ((3*q.toNat:ℕ):Time)*(5*h) := by gcongr
    _ = _ := by push_cast;ring

include run flame size start no

set_option maxHeartbeats 600000 in
theorem findLease (room : w+17*(q.toNat:Time)*H ≤ hi) :
    ∃ u p, w ≤ u ∧ u < w+17*(q.toNat:Time)*H ∧ ReservedAt A axis takeAt hi q u p := by
  let due := w+17*(q.toNat:Time)*H
  have pay : w+15*(q.toNat:Time)*H+2*H ≤ due :=
    calc
      _ ≤ w+15*(q.toNat:Time)*H+2*((q.toNat:Time)*H) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (leaseSlack size H) zero_le) _
      _ = _ := by unfold due;ring
  obtain ⟨u,t,_,late,high,call,_⟩ := latestCall (run.run (q-1) (by omega) (by omega))
    ((add_le_add_left (start.trans le_self_add) _).trans pay) room
  have paid := (lt_of_add_lt_add_right (pay.trans_lt late)).le
  have low := le_self_add.trans paid
  have last := high.trans room
  have past := call.before.trans_le high
  by_contra missing
  have done (i : ℤ) (near : i ≤ q) (p : Token) (tag : L u i = some p) :
      i = q+p.home ∧ 0 ≤ p.home := by
    have h := run.legal u ⟨start.trans low,call.before.le.trans last⟩ tag
    refine ⟨?_,h.start⟩
    by_contra bad
    have charge := (add_le_add_right (costOf h.start near H) w).trans paid
    obtain ⟨v,z,sv,vu,stay,_⟩ := traceRespite run flame start no tag
      (call.before.le.trans last) charge (lt_of_le_of_ne h.coming bad)
    exact missing ⟨v,z,sv,vu.trans past,stay⟩
  have clear (i : ℤ) (range : i < q) : L u i = none := by
    by_contra bad
    obtain ⟨z,h⟩ := Option.ne_none_iff_exists'.mp bad
    have := done i range.le z h
    omega
  have off := clear (q-1) (by omega)
  apply no u t low last call off
  apply (flame (q-1) (by omega) (by omega) u t (start.trans low) last call off).mpr
  refine .inl ⟨by omega, clear _ (by omega), ?_⟩
  rw [sub_add_cancel]
  cases h : L u q with
  | none => exact .inl rfl
  | some z =>
    have := done q le_rfl z h
    exact .inr ⟨z,rfl,by omega⟩

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

