module

public import Gacs.Paper.Frontier.ReceiptLeaseOwner

/-! §18.4. Once the head can no longer reserve a home stamp, all interior own posts vanish as well. -/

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

include run flame size start no

theorem localGone (on : 0 ≤ i ∧ i < q) (time : w+18*(q.toNat:Time)*H ≤ t)
    (last : t ≤ hi) (tag : L t i = some p) (own : p.home = i) : False := by
  let d := w+3*(q.toNat:Time)*H
  have bill : d+15*(q.toNat:Time)*H ≤ t :=
    (show d+15*(q.toNat:Time)*H = w+18*(q.toNat:Time)*H by unfold d;ring).le.trans time
  have no₁ : NoStart A axis takeAt d hi q := fun _ _ low => no _ _ (le_self_add.trans low)
  obtain ⟨u,z,su,_,held,head⟩ := traceRespite run flame (start.trans le_self_add) no₁ tag last
    ((add_le_add_right (costOf (by omega) on.2.le H) d).trans bill) (by omega)
  exact headGone run flame size start no (head own) held su

omit run flame size start no in
private theorem leaseCommit {x : ℤ} (r : MemberRun A x lo hi)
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

set_option maxHeartbeats 600000 in
theorem neverMore {i : ℤ} {t : Time} (on : 0 ≤ i ∧ i < q)
    (time : w+18*(q.toNat:Time)*H+((i+1).toNat:Time)*(2*H) ≤ t)
    (last : t ≤ hi) (blank : L t i = none) :
    ∀ r ∈ Set.Icc t hi, L r i = none := by
  let base := w+18*(q.toNat:Time)*H
  have pay : base+2*H ≤ t := by
    have one : 1 ≤ (i+1).toNat := by omega
    simpa using (show base+((1:ℕ):Time)*(2*H) ≤ t by exact le_trans (by gcongr) time)
  have first : lo ≤ base := start.trans le_self_add
  obtain ⟨u,v,l,paid,vt,read,sw,same⟩ := leaseCommit
    (run.run i on.1 (by omega)) ((add_le_add_left first _).trans pay) last
  have fresh := (lt_of_add_lt_add_right (pay.trans_lt paid)).le
  have vacant : L v i = none := (congrArg (takeAt i) same.symm).trans blank
  have gate := run.step i on.1 (by omega) u v l (vt.trans last) read
  have rear : L u (i-1) = none := by
    by_contra occupied
    obtain ⟨b,h⟩ := Option.ne_none_iff_exists'.mp occupied
    have := (gate.old h).start
    obtain ⟨_,m,_⟩ := gate.passing h (by omega)
    rw [vacant] at m
    contradiction
  intro r date
  by_contra occupied
  obtain ⟨b,h⟩ := Option.ne_none_iff_exists'.mp occupied
  obtain ⟨x,y,vy,yr,_,readNext,off,hit⟩ :=
    arose (run.run i on.1 (by omega)) (ack:=fun z => takeAt i z = some b)
      (l.trans read.before.le) (by change L v i ≠ some b;rw [vacant];simp)
      (vt.trans date.1) date.2 h
  have after : v ≤ x := le_of_not_gt fun e => readNext.stable _ e vy sw
  have whenAt := yr.trans date.2
  rcases (run.step i on.1 (by omega) x y ((l.trans read.before.le).trans after) whenAt readNext).causes
    with move|⟨_,_,a,put,fromHome⟩|hold
  · have behind := (move.source _ hit).resolve_right (fun held => off held.1)
    have lower := (run.legal x ⟨(l.trans read.before.le).trans after,
      readNext.before.le.trans whenAt⟩ behind).range.1
    have now := neverMore ⟨lower,by omega⟩ (speed (by omega) time paid)
      (read.before.le.trans (vt.trans last)) rear x ⟨read.before.le.trans after,
        readNext.before.le.trans whenAt⟩
    rw [now] at behind
    contradiction
  · exact localGone run flame size start no on
      (fresh.trans (read.before.le.trans vy.le)) whenAt put fromHome
  exact off (hold.stays.symm.trans hit)
termination_by i.toNat
decreasing_by omega

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime



