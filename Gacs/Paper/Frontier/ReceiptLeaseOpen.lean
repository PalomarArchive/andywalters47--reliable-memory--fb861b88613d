module

public import Gacs.Paper.Frontier.ReceiptLeaseUnique

/-! §18.4. Price the entire sending track with arbitrary initial stamps. A dry rear prevents any further change of reserving stamp after the single pending read. -/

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

theorem ReservedAt.increase {r : Time} (m : ReservedAt A axis takeAt d q r p) (endAt : d ≤ hi) :
    ReservedAt A axis takeAt hi q r p := by
  obtain ⟨t,last,obs,step⟩ := m.call
  exact ⟨m.seen,t,last.trans endAt,obs,step⟩

theorem Charges.cut (price : Charges A axis takeAt lo hi q)
    (first : lo ≤ w) (last : d ≤ hi) : Charges A axis takeAt w d q :=
  fun p u v early f g => price p u v (first.trans early) (f.increase last) (g.increase last)

include run flame cost size

include start no in
theorem mustOpen (room : w+2530*(q.toNat:Time)*H ≤ hi) : False := by
  let atQ := fun n : Time => w+n*q.toNat*H
  have inc {m n : Time} (h : m ≤ n) : atQ m ≤ atQ n := by unfold atQ;gcongr
  have window (n : Time) (enough : n+17 ≤ 2530) :
      ∃ u p, atQ n ≤ u ∧ u < atQ (n+17) ∧ ReservedAt A axis takeAt hi q u p := by
    have late : w ≤ atQ n := le_self_add
    have off : NoStart A axis takeAt (atQ n) hi q := fun _ _ low => no _ _ (late.trans low)
    have bill : atQ (n+17) = atQ n+17*(q.toNat:Time)*H := by unfold atQ;ring
    rw [bill]
    exact findLease run flame size (start.trans late) off
      (bill.ge.trans ((inc enough).trans room))
  have dry := dries run flame size start no ((inc (m:=37) (by norm_num)).trans room)
  obtain ⟨u,a,ua,ub,one⟩ := window 38 (by norm_num)
  obtain ⟨v,b,va,_,two⟩ := window 2505 (by norm_num)
  have first : atQ 37+H ≤ u :=
    (add_le_add_right (leaseSlack size H) (atQ 37)).trans
      ((show atQ 37+q.toNat*H = atQ 38 by unfold atQ;ring).le.trans ua)
  have time : u+2450*(q.toNat:Time)*H ≤ v :=
    (add_le_add_left ub.le _).trans
      ((show atQ (38+17)+2450*(q.toNat:Time)*H = atQ 2505 by unfold atQ;ring).le.trans va)
  have same := samePause run size start no dry le_self_add first (le_self_add.trans time) one two
  subst b
  exact (cost _ _ _ (start.trans (le_self_add.trans ua)) one two).not_ge time

theorem fastOpening (boundary : lo+H ≤ w)
    (room : w+2530*(q.toNat:Time)*H+H ≤ hi) :
    ∃ u t, lo ≤ u ∧ w < u+H ∧ w < t ∧
      t ≤ w+2530*(q.toNat:Time)*H+H ∧ PhysicalRead A (axis (q-1)) u t ∧
      L u (q-1) = none ∧ ∃ p, L t (q-1) = some p ∧ p.home = q-1 := by
  let due := w+2530*(q.toNat:Time)*H+H
  have ok : w ≤ due := le_self_add.trans le_self_add
  have low := le_self_add.trans boundary
  by_contra missing
  have absent : NoStart A axis takeAt w due q := by
    intro u t early late call gap out
    have after := early.trans_lt call.before
    exact missing ⟨u,t,low.trans early,after.trans call.short,after,late,call,gap,out⟩
  exact mustOpen (run.cut low room ok) (flame.cut low room) (cost.cut low room)
    size le_rfl absent le_self_add

theorem freshOpening (boundary : lo+H ≤ w)
    (room : w+5000*(q.toNat:Time)*H+H ≤ hi) :
    ∃ u t, lo ≤ u ∧ w < u+H ∧ w < t ∧
      t ≤ w+5000*(q.toNat:Time)*H+H ∧ PhysicalRead A (axis (q-1)) u t ∧
      L u (q-1) = none ∧ ∃ p, L t (q-1) = some p ∧ p.home = q-1 := by
  have price : w+2530*(q.toNat:Time)*H+H ≤ w+5000*(q.toNat:Time)*H+H := by gcongr;norm_num
  obtain ⟨u,t,early,cut,low,late,act⟩ :=
    fastOpening run flame cost size boundary (price.trans room)
  exact ⟨u,t,early,cut,low,late.trans price,act⟩

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


