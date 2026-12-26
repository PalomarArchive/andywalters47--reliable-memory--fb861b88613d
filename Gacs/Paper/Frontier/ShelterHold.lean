module

public import Gacs.Paper.Uniform.LiveSame23
public import Gacs.Paper.Frontier.ShelterTagGoal

/-! For any intact passage, every non-Finish hardware call after
Compute preserves the stored latch. No opening-age bound is used. -/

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

namespace Loading.Adj
open Systematic
variable {c : Live.Visit} {d k h : ℕ}

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Caller.Field
variable (b : Passage j o lo hi pivot r) (on : i < j.s.Q)
include b on
theorem preserved (lower : lo < u) (endAt : t ≤ hi)
    (act : PhysicalRead j.A (point j o i) u t) (start : j.s.compute ≤ heightAt j o i u) :
    (Caller.bank a.frame j.n (atPitch a j o t i)).latch =
      (Caller.bank a.frame j.n (atPitch a j o u i)).latch := by
  let I := Caller.Field.sampleAt a j o i u

  have tm : u ∈ Set.Icc lo hi := ⟨lower.le,act.before.le.trans endAt⟩
  have live : (a.frame.cell j.n (atPitch a j o u i)).2.kind = .member :=
    ((b.strip.rows _ tm).2.2 _ on).2
  have kept : (a.frame.cell j.n (atPitch a j o t i)).2.kind = .member :=
    ((b.strip.rows t ⟨lower.le.trans act.before.le,endAt⟩).2.2 _ on).2
  obtain ⟨aux,adv,same,panel,mem⟩ := memoryStep (n:=j.n) a act.called
    (show (a.frame.cell j.n (atPitch a j o t i)).2.kind.live by rw [kept];decide)
    (Ballot.notCut b.strip on b.time _ tm).ne
  obtain ⟨_,_,⟨head,old⟩,_⟩ := fullStep (n:=j.n) a act.called
    (show (a.frame.cell j.n (atPitch a j o t i)).2.kind.live by rw [kept];decide)
    (Ballot.notCut b.strip on b.time _ tm).ne
  have day : I.center.head = face (j.cell (atPitch a j o u i)).2 I.center.old.fresh := by
    exact head.trans (by rw [show I.center.old = Caller.bank a.frame j.n (atPitch a j o u i) from old];rfl)
  let a₀ := issueWith Live.Recover.Receiver.program j.s ⟨.guarded,305,aux⟩ I false adv same
  have h : j.s.compute ≤ I.center.head.age := by rw [day]; exact start
  have stay : a₀.mail.latch = I.center.old.latch := by
    have member : I.center.head.member = true := by rw [day];exact decide_eq_true live
    have late : 4*j.s.Q < I.center.head.age := by
      have size := (stages j.s).1
      have p : 0 < j.s.next.P := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
      have bound : 4 < j.s.plan.R := lt_of_lt_of_le (by decide) j.s.plan.large
      refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ?_ (by omega)) h
      exact lt_of_lt_of_le bound (le_trans (Nat.le_mul_of_pos_left _ j.s.plan.positive)
        (Nat.le_mul_of_pos_right _ p))
    have cold : a₀ = rawIssue Live.Recover.Receiver.program j.s ⟨.guarded,305,aux⟩ I false adv same :=
      Gacs.Paper.Uniform.Live.Deck23.issue_late _ _ _ _ _ _ _ h
    rw [cold]
    simp only [rawIssue,Bool.false_eq_true,member,↓reduceIte,armedHear,
      decide_eq_false late.not_ge,Bool.false_and,Bool.and_false,hear,h,decide_true,Bool.or_true]
  have e : a₀.mail.latch = (Caller.bank a.frame j.n (atPitch a j o u i)).latch :=
    stay.trans (congrArg Memory.latch old)
  have size : (Store.latch j.s).ok a₀.mail.latch := by rw [e]; exact legalLatch _ live
  have exactMem : Caller.bank a.frame j.n (atPitch a j o t i) =
      Store.load j.s panel (Store.store j.s a₀.mail) := mem
  rw [exactMem,Store.heard_back _ _ _ size,e]

end Loading.Adj

end
end Gacs.Paper.Frontier.WorkBand
