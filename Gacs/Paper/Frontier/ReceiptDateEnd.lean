module

public import Gacs.Paper.Frontier.ReceiptDateWave

/-! §18.1. Close the terminal special case without assuming distinct old header dates. -/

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
    (size : 2 ≤ q) (last : base ≤ hi) (label : NewMark clock q lo A.M.P.upper p)
    (here : Visit A axis takeAt clock q lo base p i t)

include run issued flame leaseFee size last label here

/-- A matching old copy can already be at its terminal. The visit used here
need not be a new commit. A conflicting later stale value would have to
come from an older mobile copy, even if a call was pending at the visit. -/
theorem farEnd (edge : i = 2*q-2) (room : t+2*H ≤ base) :
    Current A axis takeAt clock (2*q-1) (t+2*H) base := by
  obtain ⟨r,dates,got⟩ := sendNext run last label here (by omega) room
  rw [show i+1 = 2*q-1 by omega] at got
  have tBase := (le_self_add.trans room : t ≤ base)
  have valid : p.time ≤ clock p.home base := here.dated _ ⟨le_rfl,tBase⟩ _ here.tag
  intro y whenAt b hit
  have legal := run.legal y
    ⟨(le_self_add.trans (beforeClear q lo H)).trans
      (here.after.le.trans (le_self_add.trans whenAt.1)),whenAt.2.trans last⟩ hit
  have terminal := legal.coming
  have bounded := legal.stop
  have max : b.home = q-1 := by omega
  by_contra bad
  have no : L r (2*q-1) ≠ some b := by
    intro seen
    have h := Option.some.inj (seen.symm.trans got)
    exact bad (h.symm ▸ valid)
  have clear := here.after.le.trans dates.1
  have first : shelf q lo H+H ≤ r := clear
  obtain ⟨u,v,_,vy,near,call,off,live⟩ :=
    arose (run.run (2*q-1) (by omega) (by omega)) (ack:=fun x => takeAt (2*q-1) x = some b)
      ((le_self_add.trans (beforeClear q lo H)).trans clear) no
      (dates.2.trans whenAt.1) (whenAt.2.trans last) hit
  have low := (lt_of_add_lt_add_right (first.trans_lt near)).le
  have before := vy.trans whenAt.2
  have prev := supplied run (by omega) ((beforeShelf q lo H).trans low)
    (before.trans last) call off live
  exact bad (throughShelf run issued flame leaseFee size last ⟨low,call.before.le.trans before⟩
    max prev (by omega))

/-- Travel takes two upper dwells per pitch even when the other ages
and the service dates differ across the two bodies. -/
theorem counted (start : i = q-1) (room : t+(q.toNat:Time)*(2*H) ≤ base) (k : ℕ)
    (on : (k:ℤ) < q) :
    ∃ d ≤ t+(k:Time)*(2*H), Visit A axis takeAt clock q lo base p (q-1+k) d := by
  induction k with
  | zero =>
    subst i
    exact ⟨t,by simp,by simpa only [Nat.cast_zero,add_zero] using here⟩
  | succ k earlier =>
    obtain ⟨v,h,mark⟩ := earlier (by omega)
    have payment : v+2*H ≤ t+((k+1:ℕ):Time)*(2*H) := by
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc]
      exact add_le_add_left h _
    have allowed : t+((k+1:ℕ):Time)*(2*H) ≤ base :=
      le_trans (by gcongr;omega) room
    obtain ⟨d,cost,done⟩ := advance run issued flame leaseFee size last label mark (by omega)
      (payment.trans allowed)
    exact ⟨d,cost.trans payment,by
      rw [Nat.cast_succ,←add_assoc]
      exact done⟩
end Freshness

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


