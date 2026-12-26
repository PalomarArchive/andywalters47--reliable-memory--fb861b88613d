module

public import Gacs.Paper.Frontier.BankClock
public import Gacs.Paper.Time19.OpeningAge
public import Gacs.Paper.Gap15.RimAge
public import Gacs.Paper.Frontier.CallerSeparated

/-! §§16.4,19.11. The monitored body reaches every encoder age at every pitch, with the entry to Process later than the initial thaw margin. No premise about ballots, registers or ordering within a pulse. -/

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

structure Survey (o : ℤ) (u b : Time) (m : ℕ) : Prop where
  strip : j.RimStrip o u b m
  time : u+j.s.high ≤ b
  low : ∀ i < j.s.Q, clockAt a j o i u + 5644 < j.s.process
  high : ∀ i < j.s.Q, Live.Caller.due j.s ≤ clockAt a j o i b

theorem surveyed (strip : j.RimStrip o u b m) (time : u+j.s.high ≤ b)
    (high : ¬j.belowAt o m b) (low : openingAge j.r j.h o u)
    (room : 400000000 ≤ j.s.plan.R) : Survey a j o u b m := by
  refine ⟨strip,time,?_,fun i on => above a j strip time high on⟩
  intro k on
  have sz := Stage.patch_size (s:=j.s) room
  have dist := pitch_distance (s:=j.s) (n:=j.s.Q)
    (strip.rows u ⟨le_rfl,le_self_add.trans time⟩).2.1
    (by omega : j.s.Q/2 < j.s.Q) k on (by omega) (by omega)
  have low := low.1
  change 264*(stateRow j.r j.h o u (j.s.Q/2)).age.val ≤ j.s.plan.R*j.s.Q at low
  change (stateRow j.r j.h o u k).age.val + 5644 < j.s.process
  have := (Ballot.margin j.s room).1
  have rate : j.s.plan.R*j.s.Q ≤ j.s.process :=
    (Nat.mul_le_mul_right j.s.Q ((Nat.le_mul_of_pos_left _ j.s.plan.positive).trans
      (Nat.le_mul_of_pos_right _ (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1))).trans
      (show j.s.plan.K*j.s.plan.R*j.s.next.P*j.s.Q ≤ j.s.process from le_add_self)
  omega

variable (ray : Survey a j o u b m)
include ray

theorem clear (on : i < j.s.Q) (date : t ∈ Set.Icc u b)
    (old : j.s.process ≤ clockAt a j o i t + 1) :
    EarlyStrip.margin j u < t := by
  by_contra! c
  have st := Ballot.column ray.strip on ray.time
  have run : MemberRun j.A (Nineteen.place j.s o i) u t :=
    ⟨j.ground,date.1,fun y h => st.live y ⟨h.1,h.2.trans date.2⟩,
      fun y h => st.tests y ⟨h.1,h.2.trans date.2⟩⟩
  have drift := j.body_drift run (n:=2820) (by simpa only [Nat.cast_ofNat,EarlyStrip.margin] using c)
    (fun y h => Ballot.notCut ray.strip on ray.time y ⟨h.1,h.2.trans date.2⟩)
  change clockAt a j o i t ≤ clockAt a j o i u + 2*2820 + 2 at drift
  have := ray.low i on;omega

theorem increasing (on : i < j.s.Q) (lo : u ≤ q) (d : q ≤ t) (hi : t ≤ b)
    (old : j.s.process ≤ clockAt a j o i q + 1) :
    clockAt a j o i q ≤ clockAt a j o i t :=
  ray.strip.monotone on (clear a j ray on ⟨lo,d.trans hi⟩ old).le d hi

end Field

end
end Gacs.Paper.Frontier.Caller

