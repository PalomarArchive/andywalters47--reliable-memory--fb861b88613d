module

public import Gacs.Paper.Frontier.CallerOperand

/-! §19.7. Failure of the active-order condition at any pitch after the Process crossing traces to a real Wipe broadcast on an effective call there. No agreement is required on other command bits. -/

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

def wipe (o : ℤ) (u b : Time) :=
  ∃ i < j.s.Q, ∃ c d, u < c ∧ d ≤ b ∧
    PhysicalRead j.A (Nineteen.place j.s o i) c d ∧
    clockAt a j o i c + 1 = j.s.process ∧ clockAt a j o i d = j.s.process ∧
    chosen a j (atPitch a j o c i)%4 = 1

variable (on : i < j.s.Q) (awake : ¬wipe a j o u b)
include ray on awake

theorem pulse {l : Fin 3} (date : u < q) (fin : v ≤ b)
    (call : PhysicalRead j.A (Nineteen.place j.s o i) q v)
    (lo : opening j.s l ≤ clockAt a j o i q)
    (hi : clockAt a j o i q < opening j.s l + fee j.s) (bound : own k)
    (free : (ops j.s l i (clockAt a j o i q)).move k = none)
    (legal : inputs (insidePort j.s i) ((ops j.s l i (clockAt a j o i q)).action k)) :
    plane a j o v i k = actBit (Parity.source (plane a j o q) i) (plane a j o q i k)
      ((ops j.s l i (clockAt a j o i q)).action k) := by
  have _ := awake
  have tm : q ∈ Set.Icc u b := ⟨date.le,call.before.le.trans fin⟩
  have live : (j.cell (atPitch a j o q i)).2.kind = .member :=
    ((ray.strip.rows _ tm).2.2 _ on).2
  obtain ⟨aux,adv,z,center,side,back⟩ := fromLine a j call
    ((ray.strip.rows v ⟨date.le.trans call.before.le,fin⟩).2.2 _ on).2
    (Ballot.notCut ray.strip on ray.time _ tm)
  have rep := operands a j ray on tm center.2 side
  have atSite := pitch a j (ray.strip.rows _ tm) on
  have h := Live.Caller.PulseIO.tick z (j.cell (atPitch a j o q i)).2
    (bank a.frame j.n (atPitch a j o q i)) center.1 center.2 live
    l (clockAt a j o i q) aux i adv lo hi rfl atSite a.scale on bound free
  have tap : k < Live.Ribbon.count := by
    have := Pulse.bound bound;unfold Slot.boxes at this;unfold Live.Ribbon.count;omega
  refine ((back k tap).trans h).trans ?_
  by_cases off : (ops j.s l i (clockAt a j o i q)).action k = .keep
  · rw [off];rfl
  exact Pulse.depends legal off rep _ _

end Field

end
end Gacs.Paper.Frontier.Caller

