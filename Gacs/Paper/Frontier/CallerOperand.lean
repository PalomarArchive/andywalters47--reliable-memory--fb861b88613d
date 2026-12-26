module

public import Gacs.Paper.Frontier.CallerReadRow
public import Gacs.Paper.Uniform.LiveCallerPlate

/-! §§10,19.11. Every register operand of an interior gate comes from the real prior neighbor or self at the observation date. At an endpoint the gate must not request an outside operand. No assumption on those outside registers. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Live.Parity
open Live.Caller (outcome)
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Stage.Ballot (ageAt sourceAt)
open Fifteen
variable {x : ℤ} {u b t w z : Time}
open Stage
open Live.Caller.Last (slot firing valid provides)
variable {o : ℤ} {i : ℕ} {l : Fin 3} {bit : Bool}
namespace Field
variable {start finish : ℕ} {q v d r : Time}
variable (ray : Survey a j o u b m)
open Live.Caller.PulseIO (opening ops)
open Live.Parity.Pulse
variable {f : ℕ → Orders} {k : ℕ}

def insidePort (s : Level) (i : ℕ) (r : Ref) :=
  own r.2 ∧ (r.1 = some false → 0 < i) ∧ Pulse.cell i r < s.Q

def plane (o : ℤ) (t : Time) : Plane :=
  fun i => (bank a.frame j.n (atPitch a j o t i)).narrow

def reads (o : ℤ) (i : ℕ) (t : Time) (z : Ten.Input View) :=
  ∀ r, insidePort j.s i r → Live.Caller.PulseIO.operand z r = Parity.source (plane a j o t) i r

variable (on : i < j.s.Q) (date : t ∈ Set.Icc u b)
include ray on date

theorem contact (r : Ref) (ok : insidePort j.s i r) {side : Bool}
    (where' : r.1 = some side) :
    (readAt a j (Nineteen.place j.s o i) t).side side =
      atPitch a j o t (Pulse.cell i r) := by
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
  have row := ray.strip.rows t date
  have live : member j.A (Gap15.near j.A x side) t := by rw [eq];exact (row.2.2 _ ok.2.2).2
  have m := j.raw_at (row.2.2 _ on).2 live (ray.strip.safe i on _ date)
  rw [eq] at m
  exact m

theorem operands {z : Ten.Input View}
    (center : z.center.old = bank a.frame j.n (atPitch a j o t i))
    (side : ∀ r, (j.cell ((readAt a j (Nineteen.place j.s o i) t).side r)).2.kind = .member →
      seen (z.side r) (bank a.frame j.n ((readAt a j (Nineteen.place j.s o i) t).side r))) :
    reads a j o i t z := by
  intro r ok
  have m : Parity.source (plane a j o t) i r = plane a j o t (Pulse.cell i r) r.2 :=
    Pulse.addresses (x:=fun _ => plane a j o t) (t:=0) r
  rw [m]
  rcases w : r.1 with _|l
  · rw [Live.Caller.PulseIO.ground _ ok.1 w,center]
    simp only [Pulse.cell,w,plane]
  · have e := contact a j ray on date r ok w
    specialize side l
    rw [e] at side
    have h := side ((ray.strip.rows t date).2.2 _ ok.2.2).2
    rw [Live.Caller.PulseIO.side _ ok.1 w h.1,h.2]
    rfl

end Field

end
end Gacs.Paper.Frontier.Caller

