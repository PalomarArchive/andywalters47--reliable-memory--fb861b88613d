module

public import Gacs.Paper.Frontier.ReceiptDateEnd

/-! §18.1. Displace arbitrary old times throughout both live rows, for every real observed position. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen ClearLine
open Live.Mail Live.Mail.Drain
namespace Freshness
variable {s : Level} {S D : Type} {A : Scene s S D} {lo hi u v t : Time}
  {axis : ℤ → ℤ} {takeAt : ℤ → S → Option Token}
  {p : Token} {q i : ℤ} {clock : ℤ → Time → ℕ}
local notation "L" => lane A axis takeAt
local notation "H" => A.M.P.upper

variable {base : Time}
    (run : Service A axis takeAt lo hi q)
    (issued : Stamps A axis takeAt lo hi q clock)
variable (flame : Enabled A axis takeAt lo hi q)
    (leaseFee : Charges A axis takeAt lo hi q)
    (size : 2 ≤ q) (last : base ≤ hi)
include run issued flame leaseFee size last

theorem byPitch {w : Time} (label : NewMark clock q lo H p)
    (first : Visit A axis takeAt clock q lo base p (q-1) w)
    (room : w+(q.toNat:Time)*(2*H) ≤ base) (i : ℤ) :
    Current A axis takeAt clock i (w+(q.toNat:Time)*(2*H)) base := by
  by_cases valid : 0 ≤ i ∧ i < 2*q
  swap
  · intro u span y seen
    have low : lo ≤ w := (le_self_add.trans (beforeClear q lo H)).trans first.after.le
    exact False.elim (valid (run.legal _
      ⟨low.trans (le_self_add.trans span.1),span.2.trans last⟩ seen).range)
  rcases lt_or_ge i q with sending|landing
  · have openedAt : opened q lo H ≤ w :=
      (le_self_add.trans (paidShelf q lo H)).trans (le_self_add.trans first.after.le)
    have paid := openedAt.trans (le_self_add.trans room)
    exact (fromBlank run issued ⟨valid.1,sending⟩ flame leaseFee size paid last).after
      (openedAt.trans le_self_add)
  rcases (show i ≤ 2*q-1 by omega).eq_or_lt with atEnd|inside
  · let k := (q-1).toNat
    obtain ⟨d,early,seen⟩ := counted run issued flame leaseFee size last label first rfl room k (by
      unfold k;omega)
    have paid : d+2*H ≤ w+(q.toNat:Time)*(2*H) := by
      have turn : q.toNat = k+1 := by unfold k;omega
      rw [turn,Nat.cast_add,Nat.cast_one,add_mul,one_mul,←add_assoc]
      exact add_le_add_left early _
    rw [atEnd]
    exact (farEnd run issued flame leaseFee size last label seen (by unfold k;omega)
      (paid.trans room)).after paid
  let k := (i+1-q).toNat
  obtain ⟨d,early,seen⟩ := counted run issued flame leaseFee size last label first rfl room k
    (by unfold k;omega)
  have later : d ≤ w+(q.toNat:Time)*(2*H) := early.trans (by gcongr;unfold k;omega)
  rw [show q-1+(k:ℤ) = i by unfold k;omega] at seen
  exact seen.dated.after later

/-- Joint bound on the actual stamped time in every occupied slot. A later
common base can be used without re-running the transfer. -/
theorem calendar {d : Time}
    (start : clearBy q lo H ≤ d)
    (climb : clock (q-1) (clearBy q lo H) < clock (q-1) d)
    (room : renewedBy q d H + (q.toNat:Time)*(2*H) ≤ base) (i : ℤ) :
    Current A axis takeAt clock i (renewedBy q d H + (q.toNat:Time)*(2*H)) base := by
  obtain ⟨p,w,label,done,hit⟩ :=
    firstPass run issued flame leaseFee size last start climb (le_self_add.trans room)
  have cost := add_le_add_left done ((q.toNat:Time)*(2*H))
  exact (byPitch run issued flame leaseFee size last label hit (cost.trans room) i).after cost

end Freshness

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


