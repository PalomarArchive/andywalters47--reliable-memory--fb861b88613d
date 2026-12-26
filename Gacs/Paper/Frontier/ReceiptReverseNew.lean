module

public import Gacs.Paper.Frontier.ReceiptReverseRepost

/-! §18.1. Select the earliest physical placement of a label with age strictly after the requested cutoff. Require a bound on old labels at that pitch through one pending-read horizon, not a blank tape. -/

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
variable {w d : Time} {clock : ℤ → Time → ℕ} (run : Service A axis takeAt lo hi q)
    (flame : Enabled A axis takeAt lo hi q)
    (cost : Charges A axis takeAt lo hi q) (stamp : Stamps A axis takeAt lo hi q clock)
    (size : 2 ≤ q) (ratio : 2*A.M.P.upper ≤ 3*A.M.P.lower)
    (prompt : ∀ i, 0 ≤ i → i < q → Quick A (axis i) lo hi)
include run flame cost stamp size ratio prompt

local notation "H" => A.M.P.upper


variable {seed base : Time}

theorem freshAfter (cleared : lo+H ≤ seed) (init : seed ≤ base) (raised : base ≤ w)
    (slack : sameThrough q w H ≤ d)
    (march : clock (q-1) (sameThrough q w H) < clock (q-1) d)
    (budget : sweepBy q d H ≤ hi) (on : 0 ≤ i ∧ i < q)
    (later : clock i base < clock i w)
    (order : ∀ r ∈ Set.Icc lo seed, ∀ p, L r i = some p → p.home = i → p.time ≤ clock i base) :
    ∃ u v p, base < u ∧ v ≤ sweepBy q d H ∧ Birth A axis takeAt i p u v ∧
      clock i base < p.time ∧ ∀ r ∈ Set.Ico lo v, L r i ≠ some p := by
  have start := le_self_add.trans cleared
  have after := init.trans raised
  have early := start.trans after
  obtain ⟨c,h,p,wc,ht,tag,pos⟩ := reposted run flame cost stamp size ratio prompt early
    slack march budget on
  have high := ht.trans budget
  have new : clock i base < p.time := (later.trans_le
    (stamp.forward i on.1 on.2 _ _ early wc.le (tag.began.before.le.trans high))).trans_eq pos.symm
  have old (r : Time) (e : r ∈ Set.Icc lo seed) : L r i ≠ some p :=
    fun bad => new.not_ge (order r e p bad tag.home)
  obtain ⟨u,v,left,_,hit,birth,prior⟩ := bornAfter run on tag.home cleared
    (after.trans (wc.trans tag.began.before).le) high (old _ ⟨start,le_rfl⟩) tag.mark
  refine ⟨u,v,p,?_,hit.2.trans ht,birth,new,?_⟩
  · by_contra! oldAt
    rw [stamp.written i on.1 on.2 _ _ left (hit.2.trans high) birth.began
      birth.vacant p birth.mark tag.home] at new
    exact new.not_ge (stamp.forward i on.1 on.2 _ _ left oldAt
      (raised.trans ((wc.trans tag.began.before).le.trans high)))
  intro r before
  rcases le_total r seed with e|e
  · exact old r ⟨before.1,e⟩
  exact prior r ⟨e,before.2⟩

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


