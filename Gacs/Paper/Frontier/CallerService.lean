module

public import Gacs.Paper.Frontier.CallerOrder

/-! §19.11. The physical three-age gate law on the monitored column follows from the literal parity program. The central age executes the gate and the other two preserve all data registers assigned to the codec. -/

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
open Live.Caller.PulseIO (phase)
open Live.Caller.Last (row hasSlot)
variable {z₀ : ℕ}

structure Beat (o : ℤ) (u b : Time) (n : ℕ) (f : ℕ → Orders) : Prop where
  due : Field.due j.s n ∧ Field.due j.s (n+3)
  safe : Pulse.safe j.s.Q f
  fire : ∀ i < j.s.Q, ∀ k, own k → ∀ q v, u < q → v ≤ b →
    PhysicalRead j.A (Nineteen.place j.s o i) q v →
    n ≤ clockAt a j o i q → clockAt a j o i q < n+3 →
    plane a j o v i k = if clockAt a j o i q = n+1 then
      actBit (Parity.source (plane a j o q) i) (plane a j o q i k) ((f i).action k)
      else plane a j o q i k

theorem ready (z : ℕ) (h : z ≤ (Live.Caller.Last.row j.s l).duration) :
    Field.due j.s (Live.Caller.PulseIO.moment j.s l z) := by
  have e := Live.Caller.PulseIO.schedule a.scale l z h
  have p := Live.Caller.PulseIO.times j.s l
  exact ⟨p.1.trans e.1,e.2.trans p.2.le⟩

variable (awake : ¬wipe a j o u b)
include ray awake

theorem beat (z : ℕ) (h : z < (Live.Caller.Last.row j.s l).duration) :
    Beat a j o u b (Live.Caller.PulseIO.moment j.s l z) (phase j.s l z) := by
  let n := Live.Caller.PulseIO.moment j.s l z
  have next : Live.Caller.PulseIO.moment j.s l (z+1) = n+3 := by
    unfold n Live.Caller.PulseIO.moment;omega
  have active : Pulse.safe j.s.Q (phase j.s l z) :=
    dedicated (Pulse.header a.scale (hasSlot l)).toDedicated z
  refine ⟨⟨ready a j z h.le,next ▸ ready a j (z+1) h⟩,active,?_⟩
  intro i on k own q v date end' call lo hi
  rw [← next] at hi
  have e := Live.Caller.PulseIO.narrow l z i h lo hi
  have start := (Live.Caller.PulseIO.schedule a.scale _ _ h.le).1.trans lo
  have stop := hi.trans_le (Live.Caller.PulseIO.schedule a.scale _ _ h).2
  have key := active i on
  by_cases yes : clockAt a j o i q = Live.Caller.PulseIO.gate j.s l z
  · rw [ite_eq_left yes] at e
    unfold Live.Caller.PulseIO.gate at yes
    have valid : inputs (insidePort j.s i) ((phase j.s l z i).action k) := by
      by_cases idle : (phase j.s l z i).action k = .keep
      · rw [idle]; trivial
      apply Pulse.lift (key.2 k idle).2
      exact fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩
    rw [pulse a j ray on awake date end' call start stop own
      (by rw [e];exact key.1.2.2 _) (by rw [e];exact valid),e,ite_eq_left yes]
  rw [ite_eq_right yes] at e
  unfold Live.Caller.PulseIO.gate at yes
  rw [pulse a j ray on awake date end' call start stop own
    (by rw [e]) (by rw [e];trivial),e,ite_eq_right yes];rfl

end Field

end
end Gacs.Paper.Frontier.Caller

