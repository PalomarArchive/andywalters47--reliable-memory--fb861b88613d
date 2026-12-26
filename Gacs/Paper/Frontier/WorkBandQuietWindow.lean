module

public import Gacs.Paper.Frontier.WorkBandAfterJob
public import Gacs.Paper.Frontier.RecoverPulse
public import Gacs.Paper.Frontier.RecoverHold

/-! §§18, 19.5. On a real clear strip with the corrected receiver, no call changes a watched pin if the scheduled task is quiet there. The proof uses the actual bottom or simulated tape and arbitrary old mail, votes and advance bit. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Cycle
open Stage.Pending Loading


open Live.Parity.Height Live.Recover
open scoped Control
variable {installed : Literal (Receiver.plan 305) 128} {g : Goal} {K : ℕ}
    (a : Assembly.Sized g K installed) {δ : ℝ} (j : Stage a.design δ)
    {lowAge highAge : ℕ} (b : Serving.Deck j o lo hi pivot lowAge)

variable {d z : ℕ}
include b

theorem quietWindow (site : i < j.s.Q) (own : Systematic.watch k)
    (left : j.s.compute ≤ d) (right : z ≤ j.s.process)
    (keep : ∀ e, d ≤ e → e < z →
      silentAt Receiver.program ((localVisit j.s i).compute (Live.clock j.s e)) k) :
    Serving.fixed j o lo hi i d z (Serving.pin j k) := by
  intro q v date fin call after before
  have tm : q ∈ Set.Icc lo hi := ⟨date.le,call.before.le.trans fin⟩
  have live : (j.cell (j.h (point j o i) q)).2.kind = .member :=
    ((b.strip.rows _ tm).2.2 _ site).2
  obtain ⟨aux,adv,x,center,_,back⟩ := Serving.fromLine a j call
    ((b.strip.rows v ⟨date.le.trans call.before.le,fin⟩).2.2 _ site).2
    (Ballot.notCut b.strip site b.time _ tm)
  have pos := Serving.pitch a j (b.strip.rows _ tm) site
  have h : x.center.head.member = true := by
    rw [center.1]
    exact decide_eq_true live
  have age : x.center.head.age = heightAt j o i q := by rw [center.1];rfl
  have place : x.center.head.addr = ↑i := by rw [center.1];exact pos
  have small : k < Live.Ribbon.count := by unfold Systematic.watch at own;unfold Live.Ribbon.count;omega
  refine (back k small).trans ?_
  refine (noChange (dec:=Receiver.program) x adv ⟨.guarded,305,aux⟩ h
    ((left.trans after).trans_eq age.symm) (age.trans_lt (before.trans_le right)) own ?_).trans
    (congrArg (fun m : Live.Memory => m.narrow k) center.2)
  rw [age,Systematic.visit,place]
  exact keep _ after before

theorem deliveryKept (r y : Fin 3) (i : Fin (wordLength j.s)) :
    Serving.fixed j o lo hi i.val (jobEnd j.s r y) (resetAge j.s r)
      (Serving.pin j (argumentAddr y).val) := by
  obtain ⟨start,_,stop⟩ := jobDates a j b.room r y
  have site := onTape a j (i:=i)
  have fit : Systematic.watch (argumentAddr y).val := by
    fin_cases y <;> unfold Systematic.watch <;> decide
  exact quietWindow a j b site fit start stop fun _ h l => silentIssue a j r y h l site
end Cycle

end
end Gacs.Paper.Frontier.WorkBand
