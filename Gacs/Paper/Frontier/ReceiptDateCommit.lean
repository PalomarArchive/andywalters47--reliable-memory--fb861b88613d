module

public import Gacs.Paper.Frontier.ReceiptDatePin

/-! §18.1. Fix the deadline in advance and retain a real switch as the starting date. -/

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

/-- A cut at the last actual commit is needed when a blank is first noticed
between two calls. Reuse the same dated read as ClearLine.latestCall. -/
theorem commitAt {x : ℤ} (r : MemberRun A x lo hi)
    (late : lo+2*A.M.P.upper ≤ t) (last : t ≤ hi) :
    ∃ u v, lo ≤ u ∧ t < u+2*A.M.P.upper ∧ v ≤ t ∧
      PhysicalRead A x u v ∧ switch A.h x v ∧ A.h x t = A.h x v := by
  rw [two_mul,←add_assoc] at late
  have whole := (le_self_add.trans late : lo+A.M.P.upper ≤ t)
  have up' : up A.M A.h x t :=
    fun w h e => r.run.occupied _ (le_of_add_le_add_right (whole.trans e)) (h.trans last)
  have ob' : Fourteen.observed A.M A.h x t :=
    fun w h e => r.run.checks _ (le_of_add_le_add_right (whole.trans e.le)) (h.trans last)
  obtain ⟨w,h,e,c⟩ := last_switch r.run.passed up' ob' (le_add_self.trans whole)
  obtain ⟨v,vt,sw,held,top⟩ := Thirteen.latest r.ground.regular.right r.ground.regular.finite x t
  have recent := e.trans_le (add_le_add_left (top w h c) _)
  have low := lt_of_add_lt_add_right (late.trans_lt recent)
  obtain ⟨u,read⟩ := r.read_switch (le_self_add.trans_lt low) (vt.trans last) sw
  exact ⟨u,v,(lt_of_add_lt_add_right (low.trans read.short)).le,
    by rw [two_mul,←add_assoc];exact recent.trans (add_lt_add_left read.short _),vt,read,sw,held⟩

def Current (A : Scene s S D) (axis : ℤ → ℤ) (takeAt : ℤ → S → Option Token)
    (clock : ℤ → Time → ℕ) (i : ℤ) (t base : Time) :=
  ∀ u ∈ Set.Icc t base, ∀ p, lane A axis takeAt u i = some p → p.time ≤ clock p.home base

variable {base : Time}
    (run : Service A axis takeAt lo hi q)
    (issued : Stamps A axis takeAt lo hi q clock)
include run issued

/-- A commit severs the older same-site history. A later failing token would
have to be imported from the previous site or born at its own address. -/
theorem carry (bounds : 0 ≤ i ∧ i < 2*q) (early : lo ≤ v) (last : base ≤ hi)
    (cut : switch A.h (axis i) v)
    (good : ∀ p, L v i = some p → p.time ≤ clock p.home base)
    (behind : Current A axis takeAt clock (i-1) v base) :
    Current A axis takeAt clock i v base := by
  intro d span p hit
  by_contra bad
  have off : L v i ≠ some p := fun old => bad (good p old)
  obtain ⟨u,t,vt,td,_,call,no,now⟩ :=
    arose (run.run _ bounds.1 bounds.2) (ack:=fun y => takeAt i y = some p)
      early off span.1 (span.2.trans last) hit
  have after : v ≤ u := le_of_not_gt (fun e => call.stable _ e vt cut)
  have t₁ := td.trans span.2
  have t₂ := t₁.trans last
  rcases (run.step _ bounds.1 bounds.2 _ _ (early.trans after) t₂ call).causes with gate|post|paused
  · exact bad (behind _ ⟨after,call.before.le.trans t₁⟩ p
      ((gate.source p now).resolve_right (fun held => no held.1)))
  case inr.inr => exact no (paused.stays.symm.trans now)
  obtain ⟨empty,on,r,eq,home⟩ := post
  have owner : p.home = i := by
    rw [Option.some.inj (show some p = some r from now.symm.trans eq)]
    exact home
  rw [issued.written i bounds.1 on u t (early.trans after) t₂ call empty p now owner,owner] at bad
  exact bad (issued.forward i bounds.1 on _ _ (early.trans after) (call.before.le.trans t₁) last)
end Freshness

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


