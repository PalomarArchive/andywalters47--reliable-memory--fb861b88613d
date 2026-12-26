module

public import Gacs.Paper.Frontier.CallerPicked

/-! §19.7 → §20.2. Any wrong control bit in the word selected for Process needs two different paid repetitions with wrong right-hand processor outputs. Their dates are the actual terminal reads at the physical pitches. -/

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

def failed (o : ℤ) (u t : Time) (i : ℕ) (wanted : Bool) (l : Fin 3) :=
  ∃ c d q v, Witness a j o i (some l) u t c d q v ∧
    terminal a.frame j.n (atPitch a j o c (i+1)) ≠ wanted

def repeated (o : ℤ) (u b : Time) (i : ℕ) (wanted : Bool) :=
  ∃ t, PanelRead a j o i u b t ∧ ∃ l l' : Fin 3, l ≠ l' ∧
    failed a j o u t i wanted l ∧ failed a j o u t i wanted l'

include ray low room

theorem two (i : Fin (Binary.width j.s.next)) (wanted : Bool)
    (wrong : captured a j o u b i.val ≠ wanted) :
    repeated a j o u b i.val wanted := by
  obtain ⟨inside,pos⟩ := accommodation a j i
  have here : i.val < j.s.Q := by omega
  obtain ⟨t,vote⟩ := picked a j ray here low room inside pos
  let f := passes a j (atPitch a j o t i.val) false
  have failedAt (l : Fin 3) (h : f l = elect f) : failed a j o u t i.val wanted l := by
    obtain ⟨c,d,q,v,w⟩ := proofOfVote a j ray here low room inside pos (some l) vote.date vote.prior
    have equal : terminal a.frame j.n (atPitch a j o c (i.val+1)) = f l := w.arrived.trans w.equal
    exact ⟨c,d,q,v,w,fun same => wrong (vote.majority.trans (h.symm.trans (equal.symm.trans same)))⟩
  obtain ⟨l,_,v⟩ := Ballot.representative f 0
  obtain ⟨l',other,w⟩ := Ballot.representative f l
  exact ⟨t,vote,l',l,other,failedAt l' w,failedAt l v⟩

end Field

end
end Gacs.Paper.Frontier.Caller

