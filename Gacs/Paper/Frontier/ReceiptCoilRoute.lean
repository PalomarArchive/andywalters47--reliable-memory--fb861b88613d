module

public import Gacs.Paper.Frontier.ReceiptCoilSwitch

/-! §18.1. Physical services on the two bodies and all relay positions. The last receiver has no ledger and is needed only for its real reading. -/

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

structure Relay (A : Scene s S D) (axis : ℤ → ℤ) (takeAt : ℤ → S → Option Token)
    (lo hi : Time) (d q : ℤ) (book : Time → Sheet) : Prop where
  run : ∀ i, d ≤ i → i < 2*q → MemberRun A (axis i) lo hi
  log : Log d q (lane A axis takeAt) book lo hi
  step : ∀ i, d ≤ i → i < 2*q → ∀ u t, lo ≤ u → t ≤ hi →
    PhysicalRead A (axis i) u t →
    Choice d q i (lane A axis takeAt u) (lane A axis takeAt t i)

structure Pulse (A : Scene s S D) (axis : ℤ → ℤ) (takeAt : ℤ → S → Option Token)
    (lo hi : Time) (d q : ℤ) (book : Time → Sheet) (w : Time) (p : Token) : Prop extends
    Relay A axis takeAt lo hi d q book where
  since : lo ≤ w
  left : w ≤ hi
  issued : switch A.h (axis p.home) w
  tag : lane A axis takeAt w p.home = some p

def fee (book : Time → Sheet) (w : Time) (p : Token) := (book w).rate p.home

def hit (A : Scene s S D) (axis : ℤ → ℤ) (takeAt : ℤ → S → Option Token)
    (q : ℤ) (book : Time → Sheet) (p : Token) (w t : Time) (i : ℤ) :=
  ∃ v ∈ Set.Icc w t, switch A.h (axis i) v ∧ lane A axis takeAt v i = some p ∧
    (i+1 < 2*q → (book v).rate i = fee book w p)

theorem Relay.recent (a : Relay A axis takeAt lo hi d q book)
    (openAt : d ≤ i) (safe : i < 2*q) (late : lo+2*H ≤ t) (last : t ≤ hi) :
    ∃ u v, lo ≤ u ∧ t < u+2*H ∧ v ≤ t ∧ PhysicalRead A (axis i) u v ∧
      switch A.h (axis i) v ∧ L t i = L v i := by
  have r := a.run i openAt safe
  rw [two_mul,←add_assoc] at late
  have whole := (le_self_add.trans late : lo+H ≤ t)
  have up' : up A.M A.h (axis i) t :=
    fun w h e => r.run.occupied _ (le_of_add_le_add_right (whole.trans e)) (h.trans last)
  have ob' : Fourteen.observed A.M A.h (axis i) t :=
    fun w h e => r.run.checks _ (le_of_add_le_add_right (whole.trans e.le)) (h.trans last)
  obtain ⟨z,h,e,c⟩ := last_switch r.run.passed up' ob' (le_add_self.trans whole)
  obtain ⟨v,vt,sw,held,top⟩ := Thirteen.latest r.ground.regular.right r.ground.regular.finite (axis i) t
  have recent := e.trans_le (add_le_add_left (top z h c) _)
  have low := lt_of_add_lt_add_right (late.trans_lt recent)
  obtain ⟨u,read⟩ := r.read_switch (le_self_add.trans_lt low) (vt.trans last) sw
  exact ⟨u,v,(lt_of_add_lt_add_right (low.trans read.short)).le,
    by rw [two_mul,←add_assoc];exact recent.trans (add_lt_add_left read.short _),
    vt,read,sw,congrArg (takeAt i) held⟩

theorem Relay.debit (a : Relay A axis takeAt lo hi d q book) (on : inside d q i)
    (low : lo ≤ u) (last : t ≤ hi) (call : PhysicalRead A (axis i) u t) :
    (book t).rate i = (book u).rate i - gap d q ((book t).mark i) ((book u).mark i) :=
  ((a.log.moves _ _ low call.before.le last).single i on
    (fun z f g => congrArg (takeAt i) (call.held z f g))).2


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

