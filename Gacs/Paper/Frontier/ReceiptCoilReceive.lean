module

public import Gacs.Paper.Frontier.ReceiptCoilRoute

/-! §18.1. Every true copy from an upstream witness has exactly its predecessor rank. A distinct refusal to accept a ready stamp is a strictly earlier mobile one. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Live.Mail Live.Mail.Drain
namespace Coil
open ClearLine Spool.Mark
set_option maxRecDepth 3200
set_option maxHeartbeats 600000
variable {s : Level} {S D : Type} {A : Scene s S D} {lo hi u v t w z : Time}
  {axis : ℤ → ℤ} {takeAt : ℤ → S → Option Token} {p b m : Token}
  {d q i y : ℤ} {book : Time → Sheet}
local notation "L" => lane A axis takeAt
local notation "H" => A.M.P.upper

variable (a : Relay A axis takeAt lo hi d q book)
include a

theorem Relay.equal (on : inside d q i) (first : lo ≤ u) (before : u ≤ hi)
    (here : L u i = some p) (next : L u (i+1) = some p) (far : i+2 < 2*q) :
    (book u).rate (i+1) = (book u).rate i := by
  have snap := a.log.data u ⟨first,before⟩
  have side := snap.seq _ on.1 far
  rw [snap.chart.letter on here,snap.chart.letter ⟨by have := on.1;omega,by omega⟩ next,
    gap_self,add_zero] at side
  exact side

theorem Relay.copy (on : inside d q (i+1)) (low : lo ≤ u) (last : t ≤ hi)
    (call : PhysicalRead A (axis (i+1)) u t)
    (input : L u i = some p) (output : L t (i+1) = some p) :
    (book t).rate (i+1) = (book u).rate i := by
  have snap := a.log.data u ⟨low,call.before.le.trans last⟩
  have left := (snap.chart.lower input).trans (snap.chart.bounded input).passed
  have far : i+2 < 2*q := by have := on.2;omega
  have edge := snap.seq i left far
  have old := snap.chart.letter ⟨left,by omega⟩ input
  have new := (a.log.data t ⟨low.trans call.before.le,last⟩).chart.letter on output
  rw [a.debit on low last call,new,edge,old]
  omega

theorem Relay.offer (low : lo ≤ u) (last : t ≤ hi)
    (call : PhysicalRead A (axis (i+1)) u t)
    (input : L u i = some p) (mobile : i < q+p.home) :
    L t (i+1) = some p ∨
    ∃ b, L u (i+1) = some b ∧ i+1 < q+b.home ∧ (book u).rate i < (book u).rate (i+1) := by
  have early := call.before.le.trans last
  have snap := a.log.data u ⟨low,early⟩
  have lower := snap.chart.lower input
  have title := snap.chart.bounded input
  have passed := title.passed
  have stop := title.stop
  have size := snap.chart.size
  have start := snap.chart.start
  have gate := a.step _ (by omega) (by omega) u t low last call
  have back : L u (i+1-1) = some p := by rwa [add_sub_cancel_right]
  have free : Drain.ready q (i+1) (L u) := by
    intro c seen
    cases Option.some.inj (back.symm.trans seen)
    omega
  rcases gate.choice with through|⟨blank,short,n,raised,own⟩|rest
  case inr.inl =>
    have inRange : inside d q (i+1) := by unfold inside;omega
    have allowed := (snap.chart.write inRange gate).east (by omega)
    rw [raised,add_sub_cancel_right,snap.chart.letter ⟨by omega,by omega⟩ input] at allowed
    obtain ⟨_,empty⟩ := snap.chart.empty inRange blank
    rw [empty] at allowed
    simp only [update] at allowed
    rcases allowed.2.2 with eq|⟨_,⟨z,nz,zp|⟨no,_⟩⟩|⟨_,bad,_⟩⟩
    · contradiction
    · cases Spool.Mark.ink.inj (zp.trans nz.symm); omega
    · contradiction
    contradiction
  case inr.inr => rw [rest.rear] at back;contradiction
  rw [coast] at through
  cases h : L u (i+1) with
  | none =>
    rw [h] at through
    exact .inl (through.trans ((ite_eq_left free).trans back))
  | some b =>
    by_cases eq : p=b
    · subst b
      left
      rw [h] at through
      exact through.trans (by dsimp only;split <;> first | exact back | rfl)
    by_cases finish : L u (i+1+1) = some b ∨ i+1=q+b.home
    · rw [h] at through
      exact .inl (through.trans ((ite_eq_left (And.intro free finish)).trans back))
    have bound := snap.chart.bounded h
    have l := snap.chart.lower h
    have e := bound.coming
    have z := bound.stop
    have moving : i+1 < q+b.home := lt_of_le_of_ne e (fun r => finish (.inr r))
    have far : i+2 < 2*q := by omega
    have on : inside d q i := ⟨by omega,by omega⟩
    have rate := snap.seq _ on.1 far
    have pair := snap.chart.front on far
    rw [snap.chart.letter on input,snap.chart.letter ⟨by omega,by omega⟩ h] at rate pair
    right
    refine ⟨b,rfl,moving,?_⟩
    have rel := pair.resolve_left eq
    simp only [gap] at rate
    omega


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

