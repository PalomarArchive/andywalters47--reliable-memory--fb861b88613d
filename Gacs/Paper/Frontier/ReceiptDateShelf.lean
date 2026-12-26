module

public import Gacs.Paper.Frontier.ReceiptDateLead

/-! §18.1. Bound every mobile copy of the leading address by 2545QH. No assumption about its old date. -/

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

def shelf (q : ℤ) (lo h : Time) := lo+2545*(q.toNat:Time)*h

theorem paidShelf (q : ℤ) (lo h : Time) :
    opened q lo h + (q.toNat:Time)*(5*h) ≤ shelf q lo h := by
  unfold opened shelf
  refine le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ 6*(q.toNat:Time)*h)) ?_
  exact le_of_eq (by ring)

variable {base : Time}
    (run : Service A axis takeAt lo hi q)
    (issued : Stamps A axis takeAt lo hi q clock)
variable (flame : Enabled A axis takeAt lo hi q)
    (leaseFee : Charges A axis takeAt lo hi q)
include run issued flame leaseFee

theorem mobileDate {i : ℤ} {t : Time} (size : 2 ≤ q) (last : base ≤ hi)
    (date : t ≤ base) (label : p.home = q-1) (seen : L t i = some p)
    (on : i < 2*q-1)
    (paid : opened q lo H + ((i+1-q).toNat:Time)*(5*H) ≤ t) :
    p.time ≤ clock p.home base := by
  have low := (le_self_add.trans paid : opened q lo H ≤ t)
  have floor : lo ≤ opened q lo H := le_self_add
  have passed := (run.legal _ ⟨floor.trans low,date.trans last⟩ seen).passed
  rcases lt_or_ge i q with early|late
  · exact fromBlank run issued (by omega) flame leaseFee size (low.trans date) last _ ⟨low,date⟩ _ seen
  have fee : opened q lo H + 5*H ≤ t := by
    have one : 1 ≤ (i+1-q).toNat := by omega
    simpa using (show opened q lo H + ((1:ℕ):Time)*(5*H) ≤ t by
      exact le_trans (by gcongr) paid)
  obtain ⟨u,_,ut,price,old⟩ := mobileMax run ⟨late,on⟩ (date.trans last)
    ((add_le_add_left floor _).trans fee) label seen
  exact mobileDate size last (ut.le.trans date) label old (by omega)
    (speed (by omega) paid price)
termination_by (i+1-q).toNat
decreasing_by omega

theorem throughShelf (size : 2 ≤ q) (last : base ≤ hi)
    (dates : t ∈ Set.Icc (shelf q lo H) base)
    (label : p.home = q-1) (seen : L t i = some p) (on : i < 2*q-1) :
    p.time ≤ clock p.home base := by
  apply mobileDate run issued flame leaseFee size last dates.2 label seen on
  exact le_trans (by gcongr;omega) ((paidShelf q lo H).trans dates.1)
end Freshness

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


