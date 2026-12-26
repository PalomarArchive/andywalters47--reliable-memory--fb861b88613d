module

public import Gacs.Paper.Frontier.ReceiptCoilThreshold

/-! §18.1. A moving predecessor cannot be held by a terminal receiver on its left. Trace every occupied obstruction to a genuine earlier copy or to the absence of an acknowledgement. -/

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
variable {c : ℤ}
local notation "base" => Sheet.rate (book w) c
local notation "warm" => fillTime q w H

variable (a : Threshold A axis takeAt lo hi d q book w c)
include a

omit a in
theorem Chart.rearReady {x : Lane} {r : ℤ → Mark} (h : Chart d q x r)
    (seen : x i = some m) (mobile : i < q+m.home) : Drain.ready q i x := by
  intro b prev
  have lower := h.lower prev
  have behind := h.bounded prev
  have active := h.bounded seen
  have enough := active.stop
  have start := behind.passed
  have finishAt := behind.coming
  by_contra! no
  have on : inside d q (i-1) := ⟨by omega,by omega⟩
  obtain ⟨z,e,endAt⟩ := h.mobile on (by omega) prev (by omega)
  rw [sub_add_cancel,h.letter ⟨by omega,by omega⟩ seen] at e
  cases Spool.Mark.ink.inj e
  omega

theorem Threshold.causes (early : warm ≤ u) (last : t ≤ hi)
    (call : PhysicalRead A (axis i) u t)
    (seen : L t i = some m) (mobile : i < q+m.home)
    (priorTag : base < (book t).rate i) :
    (L u (i-1) = some m ∧ (book u).rate (i-1) = (book t).rate i) ∨
      (L u i = some m ∧ L u (i+1) ≠ some m ∧ (book u).rate i = (book t).rate i) := by
  have paid := a.since.trans (le_self_add.trans early)
  have h := (a.log.data t ⟨paid.trans call.before.le,last⟩).chart
  have top := (h.bounded seen).stop
  have on : inside d q i :=
    ⟨(h.lower seen).trans (h.bounded seen).passed,by omega⟩
  have prior := (a.log.data u ⟨paid,call.before.le.trans last⟩).chart
  have free := a.noOrigin priorTag on early last call
  have cause : L u (i-1) = some m ∨ (L u i = some m ∧ L u (i+1) ≠ some m) := by
    have e := free.symm.trans seen
    unfold coast at e
    cases h : L u i with
    | none =>
      rw [h] at e;dsimp only at e
      split at e
      · exact .inl e
      contradiction
    | some b =>
      rw [h] at e;dsimp only at e
      split at e
      · exact .inl e
      next blocked =>
        cases Option.some.inj e
        exact .inr ⟨rfl,fun s => blocked ⟨prior.rearReady h mobile,.inl s⟩⟩
  rcases cause with back|⟨own,next⟩
  · left;refine ⟨back,?_⟩
    have eq : i-1+1=i := by omega
    have n := a.toRelay.copy (i:=i-1) (by rwa [eq]) paid last
      (by rwa [eq]) back (by rwa [eq])
    rwa [eq,eq_comm] at n
  right
  refine ⟨own,next,?_⟩
  rw [a.toRelay.debit on paid last call,h.letter on seen,prior.letter on own,gap_self,sub_zero]

theorem Threshold.emerged (seen : L t i = some m) (mobile : i < q+m.home)
    (priorTag : base < (book t).rate i) (early : warm+H ≤ u)
    (order : u ≤ t) (last : t ≤ hi) (absent : L u i ≠ some m) :
    ∃ z, warm ≤ z ∧ z < t ∧ u < z+H ∧
      L z (i-1) = some m ∧ (book t).rate i ≤ (book z).rate (i-1) := by
  have low := a.since.trans ((le_self_add.trans le_self_add).trans early)
  have h := (a.log.data t ⟨low.trans order,last⟩).chart
  have top := (h.bounded seen).stop
  have on : inside d q i := ⟨(h.lower seen).trans (h.bounded seen).passed,by omega⟩
  obtain ⟨z,r,ur,rt,room,call,off,new⟩ := arose (a.run i on.1 (by omega))
    (ack:=fun e => takeAt i e = some m) low absent order last seen
  have paid := (lt_of_add_lt_add_right (early.trans_lt room)).le
  have past := (a.log.moves r t (low.trans ur.le) rt last).mono _ on
  have source := a.causes paid (rt.trans last) call new mobile (priorTag.trans_le past)
  have back := source.resolve_right (fun e => off e.1)
  exact ⟨z,paid,call.before.trans_le rt,room,back.1,past.trans_eq back.2.symm⟩


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime



