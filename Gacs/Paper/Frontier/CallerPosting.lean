module

public import Gacs.Paper.Frontier.CallerAperture

/-! §19.7. On the physical member trace the actual ballot register carries the old prepared bit at the copy age. At the earlier staging age that bit comes from the right terminal, or is forced to zero in the random pass. -/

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
variable (awake : ¬wipe a j o u b)
variable (on : i < j.s.Q)

open Live.Caller.Panel
open Live.Systematic
open Live.Caller.Ballots
variable {ell : Option (Fin 3)} {w₀ : ℕ}
variable (low : lowRow j.r j.h o u) (room : 400000000 ≤ j.s.plan.R)
variable (inside : i < Desk.stem Access.fixed j.s) (pos : i + 1 < j.s.Q)

def ballot (ell : Option (Fin 3)) := pin a j (Live.low (target ell))

include ray on

theorem posted (ell : Option (Fin 3)) (date : t ∈ Set.Icc u b)
    (old : clockAt a j o i t < j.s.process) :
    readRule a j o u t i (pulseAt j.s ell) (clockAt a j o i t) (ballot a j ell)
      (fun q => pin a j Header.prepared (atPitch a j o q i)) := by
  intro q v begin' end' call lo hi
  have view := aperture a j ray on begin' (end'.trans date.2) call
  obtain ⟨aux,adv,eq⟩ := view.effect
  have h := Live.Caller.Ballots.delivered (charge a j) a.scale on _ aux adv
    view.member view.addr view.day (hi.trans_lt old) lo
  have small : Live.low (target ell) < Live.Ribbon.count := by
    have := (Live.Caller.Ballots.spare ell).1
    unfold Slot.boxes at this
    unfold Live.Ribbon.count;omega
  rw [view.old] at h
  exact (eq _ small).trans h

include inside pos
theorem staged (ell : Option (Fin 3)) (date : t ∈ Set.Icc u b)
    (old : clockAt a j o i t = pulseAt j.s ell) :
    readRule a j o u t i (pulseAt j.s ell - 2) (clockAt a j o i t)
      (pin a j Header.prepared) (contribution a j o i ell) := by
  intro q v begin' end' call lo hi
  have view := aperture a j ray on begin' (end'.trans date.2) call
  obtain ⟨aux,adv,eq⟩ := view.effect
  have h := Live.Caller.Ballots.sampled (charge a j) ell inside _ aux adv
    view.member view.addr view.day lo (hi.trans_eq old)
  have date' : q ∈ Set.Icc u b := ⟨begin'.le,call.before.le.trans (end'.trans date.2)⟩
  rw [view.old,receives a j ray on pos date'] at h
  exact (eq Header.prepared (by decide)).trans h

end Field

end
end Gacs.Paper.Frontier.Caller

