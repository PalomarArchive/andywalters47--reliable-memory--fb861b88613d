module

public import Gacs.Paper.Frontier.CallerTimed

/-! §§16.4,19.7. A read at any Compute age comes from the last effective crossing that writes its value. Only calls between the writing age and the observed age need a preservation argument. Repeated calls and unsettled ages earlier in the period are allowed. -/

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

def readRule (o : ℤ) (u b : Time) (i phase limit : ℕ) (read : j.L.S → Bool)
    (input : Time → Bool) :=
  ∀ q v, u < q → v ≤ b → PhysicalRead j.A (Nineteen.place j.s o i) q v →
    phase ≤ clockAt a j o i q → clockAt a j o i q ≤ limit →
      read (atPitch a j o v i) =
        if clockAt a j o i q = phase then input q else read (atPitch a j o q i)

include ray on low room

theorem sampledAt (date : t ∈ Set.Icc u b)
    (read : j.L.S → Bool) (input : Time → Bool) (start : j.s.compute ≤ n)
    (high : n < clockAt a j o i t) (rule : readRule a j o u t i n (clockAt a j o i t) read input) :
    ∃ q v, Edge a j (Nineteen.place j.s o i) u t q v n ∧ input q = read (atPitch a j o t i) := by
  let x := Nineteen.place j.s o i
  have st := Ballot.column ray.strip on ray.time
  have run : MemberRun j.A x u t := ⟨j.ground,date.1,
    fun y h => st.live y ⟨h.1,h.2.trans date.2⟩,fun y h => st.tests y ⟨h.1,h.2.trans date.2⟩⟩
  have safe : ∀ y ∈ Set.Icc u t, ageAt j x y < j.s.U-1 :=
    fun y h => Ballot.notCut ray.strip on ray.time y ⟨h.1,h.2.trans date.2⟩
  have prior := earlyDay a j ray on low room
  have below : ageAt j x u + 0 < n := by change clockAt a j o i u + 0 < n;omega
  obtain ⟨q,v,began,stop,call,first,last,origin,_⟩ :=
    sourceAt run safe n 0 read input (by
      intro grid k yes change
      obtain ⟨c,act,eq⟩ := PairGrid.active (A:=j.A) grid run yes change
      refine ⟨c,act,eq,fun reached => ?_⟩
      have before : u < grid.date (k+1) :=
        (grid.point yes.le).1.trans_lt (grid.strict k _ (Nat.lt_succ_self _) yes)
      have after : u < c := by
        by_contra! rev
        have same : j.h x u = j.h x c := act.held u rev before
        unfold Ballot.ageAt at below
        rw [same] at below
        exact below.not_ge reached
      have end' : grid.date (k+1) ≤ t := (grid.point yes).2.1
      have cut : c ≤ t := act.before.le.trans end'
      have early := during a j ray on low room ⟨after.le,cut.trans date.2⟩ (start.trans reached)
      have bound : clockAt a j o i c ≤ clockAt a j o i t :=
        ray.strip.monotone on early.le cut date.2
      exact rule c _ after end' act reached bound) below high
  exact ⟨q,v,⟨began,stop,call,first,last⟩,origin⟩

end Field

end
end Gacs.Paper.Frontier.Caller

