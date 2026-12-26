module

public import Gacs.Paper.Frontier.RecoverFeeds
public import Gacs.Paper.Frontier.CallerOperand

/-! §§10, 13. Every pulse source is a real neighbouring member or the centre. The geometric age argument is independent of any stale order. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading.Serving
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Live.Recover
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
variable {lowAge highAge : ℕ}
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

open scoped Control
open Parity.Pulse
variable {installed : Literal (Receiver.plan 305) 128} {g : Goal} {K : ℕ}
    (a : Assembly.Sized g K installed) {δ : ℝ} (j : Stage a.design δ)
variable (b : Deck j o lo hi pivot lowAge)

theorem pitch {t : Time} (band : members j.r j.h o t) (on : i < j.s.Q) :
    (j.cell (j.h (Nineteen.place j.s o i) t)).2.core.val.addr.val = i := by
  let h := (stateRow j.r j.h o t i).toHead
  have g : Twelve.legal h := (j.cell (j.h (Nineteen.place j.s o i) t)).2.core.property
  have r := (inner_iff 0 h).mp ((Twelve.placed 0 h g).1 (band.2.2 i on).2)
  have n : Twelve.index h = (i:ℤ) := band.1.2 i on
  exact (Int.emod_eq_of_lt r.1 r.2).symm.trans n

def insidePort (s : Level) (i : ℕ) (r : Ref) :=
  own r.2 ∧ (r.1 = some false → 0 < i) ∧ Pulse.cell i r < s.Q

def reads (o : ℤ) (i : ℕ) (t : Time) (z : Ten.Input View) :=
  ∀ r, insidePort j.s i r → Live.Caller.PulseIO.operand z r = Parity.source (plane j o t) i r

variable (on : i < j.s.Q) (date : t ∈ Set.Icc lo hi)
include b on date

theorem contact (r : Ref) (ok : insidePort j.s i r) {side : Bool}
    (where' : r.1 = some side) :
    (readAt a j (Nineteen.place j.s o i) t).side side =
      j.h (point j o (Pulse.cell i r)) t := by
  let x := Nineteen.place j.s o i
  have eq : Gap15.near j.A x side = Nineteen.place j.s o (Pulse.cell i r) := by
    unfold Pulse.cell
    rw [where']
    cases side
    · have e := ok.2.1 where'
      cases i with
      | zero => omega
      | succ i => exact (j.pitch_next o i).2
    exact (j.pitch_next o i).1
  have row := b.strip.rows t date
  have live : member j.A (Gap15.near j.A x side) t := by rw [eq];exact (row.2.2 _ ok.2.2).2
  have m := j.raw_at (row.2.2 _ on).2 live (b.strip.safe i on _ date)
  rw [eq] at m
  exact m

theorem operands {z : Ten.Input View}
    (center : z.center.old = Caller.bank a.frame j.n (j.h (point j o i) t))
    (side : ∀ r, (j.cell ((readAt a j (Nineteen.place j.s o i) t).side r)).2.kind = .member →
      Caller.Field.seen (z.side r) (Caller.bank a.frame j.n ((readAt a j (Nineteen.place j.s o i) t).side r))) :
    reads a j o i t z := by
  intro r ok
  have m : Parity.source (plane j o t) i r = plane j o t (Pulse.cell i r) r.2 :=
    Pulse.addresses (x:=fun _ => plane j o t) (t:=0) r
  rw [m]
  rcases w : r.1 with _|l
  · rw [Live.Caller.PulseIO.ground _ ok.1 w,center]
    simp only [Pulse.cell,w,plane]
    rfl
  · have e := contact a j b on date r ok w
    specialize side l
    rw [e] at side
    have h := side ((b.strip.rows t date).2.2 _ ok.2.2).2
    rw [Live.Caller.PulseIO.side _ ok.1 w h.1,h.2]
    rfl

end
end Gacs.Paper.Frontier.WorkBand.Loading.Serving
