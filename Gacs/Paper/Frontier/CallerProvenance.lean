module

public import Gacs.Paper.Frontier.CallerPosting

/-! §19.7. For each prefix ballot we identify two dated physical calls. The old Cpt bit at the first call reaches register 98, then the copy at the second call reaches the observed candidate. Neither age alignment between sites nor clean initial memories are needed. -/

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
variable (low : openingAge j.r j.h o u) (room : 400000000 ≤ j.s.plan.R)
variable (inside : i < Desk.stem Access.fixed j.s) (pos : i + 1 < j.s.Q)

structure Witness (o : ℤ) (i : ℕ) (ell : Option (Fin 3)) (u t c d q v : Time) : Prop where
  load : Edge a j (Nineteen.place j.s o i) u q c d (pulseAt j.s ell-2)
  copy : Edge a j (Nineteen.place j.s o i) u t q v (pulseAt j.s ell)
  arrived : contribution a j o i ell c = pin a j Header.prepared (atPitch a j o q i)
  equal : pin a j Header.prepared (atPitch a j o q i) = ballot a j ell (atPitch a j o t i)

include ray on low room inside pos

theorem proofOfVote (ell : Option (Fin 3)) (date : t ∈ Set.Icc u b)
    (pre : clockAt a j o i t + 1 = j.s.process) :
    ∃ c d q v, Witness a j o i ell u t c d q v := by
  obtain ⟨h,d',_,z⟩ := Live.Caller.Ballots.times ell (charge a j)
  obtain ⟨q,v,copy,e⟩ := sampledAt a j ray on low room date _ _
    (show j.s.compute ≤ pulseAt j.s ell by omega) (by omega)
    (posted a j ray on ell date (by omega))
  have qd : q ∈ Set.Icc u b := ⟨copy.below.le,copy.call.before.le.trans (copy.bound.trans date.2)⟩
  have qa : clockAt a j o i q = pulseAt j.s ell := copy.old
  obtain ⟨c,d,w,y⟩ := sampledAt a j ray on low room qd _ _
    (show j.s.compute ≤ pulseAt j.s ell - 2 by omega) (by omega)
    (staged a j ray on inside pos ell qd qa)
  exact ⟨c,d,q,v,w,copy,y,e⟩

theorem randomZero (date : t ∈ Set.Icc u b)
    (pre : clockAt a j o i t + 1 = j.s.process) :
    pin a j 110 (atPitch a j o t i) = false := by
  obtain ⟨_,_,_,_,w⟩ := proofOfVote a j ray on low room inside pos none date pre
  exact (w.arrived.trans w.equal).symm

end Field

end
end Gacs.Paper.Frontier.Caller

