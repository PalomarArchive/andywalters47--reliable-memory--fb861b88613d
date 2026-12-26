module

public import Gacs.Paper.Frontier.ReceiptDateCommit

/-! §18.1. A blank under active transmission removes the need for any bound on old sender dates. -/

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

theorem Current.after (h : Current A axis takeAt clock i u hi) (later : u ≤ t) :
    Current A axis takeAt clock i t hi :=
  fun r h₁ => h r ⟨later.trans h₁.1,h₁.2⟩

variable {base : Time}
    (run : Service A axis takeAt lo hi q)
    (issued : Stamps A axis takeAt lo hi q clock)
include run issued

/-- A blank observed at a sending pitch was preceded by a blank behind it,
even if one of the other senders was simultaneously posting. This yields a
staggered causal cut leading back to the first sender. -/
theorem blankPast {i : ℤ} {t : Time} (on : 0 ≤ i ∧ i < q)
    (before : lo+((i+1).toNat:Time)*(2*H) ≤ t)
    (paid : t ≤ base) (last : base ≤ hi) (off : L t i = none) :
    Current A axis takeAt clock i t base := by
  have need : lo+2*H ≤ t := by
    have one : 1 ≤ (i+1).toNat := by omega
    simpa using (show lo+((1:ℕ):Time)*(2*H) ≤ t by
      exact le_trans (by gcongr) before)
  obtain ⟨u,v,l,cost,vt,call,sw,same⟩ := commitAt
    (run.run i on.1 (by omega)) need (paid.trans last)
  have vacant : L v i = none := (congrArg (takeAt i) same.symm).trans off
  have gate := run.step i on.1 (by omega) u v l (vt.trans (paid.trans last)) call
  have rear : L u (i-1) = none := by
    by_contra occupied
    obtain ⟨p,h⟩ := Option.ne_none_iff_exists'.mp occupied
    have := (gate.old h).start
    obtain ⟨_,m,_⟩ := gate.passing h (by omega)
    rw [vacant] at m
    contradiction
  have prior : Current A axis takeAt clock (i-1) u base := by
    by_cases lower : 0 ≤ i-1
    · exact blankPast ⟨lower,by omega⟩ (speed (by omega) before cost)
        (call.before.le.trans (vt.trans paid)) last rear
    intro r d p h
    exact False.elim (lower (run.legal _ ⟨l.trans d.1,d.2.trans last⟩ h).range.1)
  exact (carry run issued (by omega) (l.trans call.before.le) last sw
    (by intro p seen;rw [vacant] at seen;contradiction)
    (prior.after call.before.le)).after vt
termination_by i.toNat
decreasing_by omega

def opened (q : ℤ) (lo h : Time) := lo+2534*(q.toNat:Time)*h

/-- Every sending date is bounded by the current clock from this cut on, including a
stamp with a different origin from the sender holding it. -/
theorem fromBlank (on : 0 ≤ i ∧ i < q) (flame : Enabled A axis takeAt lo hi q)
    (leaseFee : Charges A axis takeAt lo hi q) (size : 2 ≤ q)
    (enough : opened q lo H ≤ base) (last : base ≤ hi) :
    Current A axis takeAt clock i (opened q lo H) base := by
  let start := lo+((q-1+1).toNat:Time)*(2*H)
  have eq : start+2532*(q.toNat:Time)*H = opened q lo H := by
    unfold start opened
    rw [sub_add_cancel]
    ring
  obtain ⟨t,range,blank⟩ := relieved run flame leaseFee size on
    (show lo ≤ start from le_self_add) (eq.le.trans (enough.trans last))
  have done := range.2.trans eq.le
  exact (blankPast run issued on (le_trans (by unfold start;gcongr;omega) range.1) (done.trans enough) last blank).after done

end Freshness

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


