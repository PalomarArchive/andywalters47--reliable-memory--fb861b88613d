module

public import Gacs.Paper.Frontier.ReceiptTransitRule

/-! §18.1. Follow one newly stamped item. In the absence of a matching visit farther ahead, a copy at an intermediate position cannot disappear. Use the actual holding interval of the call, including the case of an earlier observation pending at the analysis start. -/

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

structure Launch (A : Scene s S D) (axis : ℤ → ℤ) (takeAt : ℤ → S → Option Token)
    (w : Time) (p : Token) : Prop where
  committed : switch A.h (axis p.home) w
  tag : lane A axis takeAt w p.home = some p
  clear : ∀ i, p.home < i → lane A axis takeAt w i ≠ some p

def Missing (A : Scene s S D) (axis : ℤ → ℤ) (takeAt : ℤ → S → Option Token)
    (w t : Time) (p : Token) (i : ℤ) :=
  ∀ d ∈ Set.Icc w t, ∀ n, i ≤ n → lane A axis takeAt d n ≠ some p

theorem Missing.part {w : Time} {n : ℤ} (none : Missing A axis takeAt w t p i)
    (left : i ≤ n) (right : u ≤ t) : Missing A axis takeAt w u p n :=
  fun d h k e => none d ⟨h.1,h.2.trans right⟩ k (left.trans e)

local notation "L" => lane A axis takeAt
variable {w : Time} (run : Service A axis takeAt lo hi q)
include run

theorem serviceAt (valid : 0 ≤ i ∧ i < 2*q)
    (late : lo+2*A.M.P.upper ≤ t) (last : t ≤ hi) :
    ∃ u, lo ≤ u ∧ u < t ∧ t < u+2*A.M.P.upper ∧ Flow q i (L u) (L t i) := by
  obtain ⟨u,v,early,date,vt,call,out⟩ := latestCall (run.run _ valid.1 valid.2) late last
  have step := run.step _ valid.1 valid.2 u v early (vt.trans last) call
  have h : L t i = L v i := congrArg (takeAt i) out
  exact ⟨u,early,call.before.trans_le vt,date,h.symm ▸ step⟩


theorem holds (issued : switch A.h (axis i) w) (tag : L w i = some p)
    (unseen : Missing A axis takeAt w t p (i+1))
    (moving : i < q+p.home) (start : lo ≤ w) (later : w ≤ t) (last : t ≤ hi) :
    L t i = some p := by
  have info := (run.legal w ⟨start,later.trans last⟩ tag).range
  by_contra dropped
  obtain ⟨u,r,wr,rt,_,act,old,out⟩ :=
    arose (run.run _ info.1 info.2) (ack:=fun x => takeAt i x ≠ some p) start
      (not_not.mpr tag) later last dropped
  have after : w ≤ u := le_of_not_gt (fun e => act.stable _ e wr issued)
  have gate := run.step _ info.1 info.2 _ _ (start.trans after) (rt.trans last) act
  exact out (gate.waitFor (not_not.mp old) moving (unseen u
    ⟨after,act.before.le.trans rt⟩ _ le_rfl))
end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

