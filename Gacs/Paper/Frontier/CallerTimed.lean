module

public import Gacs.Paper.Frontier.CallerMust
public import Gacs.Paper.Uniform.LiveCallerElected

/-! §§11.6,16.4,19.7. On the monitored row the Compute intervals have already cleared the thaw margin, even in the bottom alphabet. Every prefix pitch and the processor immediately to its right are inside the same colony. -/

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

theorem charge : PaidFor j.s := by
  have r : 400000000 ≤ j.s.plan.R := Stage.Pending.room_of_width j.s a.margins.smallGap
  have f := (Ballot.margin j.s r).1
  have h : j.s.process = j.s.compute + j.s.compute := rfl
  have q := (stages j.s).1
  change 2 + 2 * ((305+42)*j.s.Q) + 2*j.s.Q ≤ j.s.compute / 3 / 4
  omega

theorem accommodation (i : Fin (Binary.width j.s.next)) :
    i.val < Desk.stem Access.fixed j.s ∧ i.val + 1 < j.s.Q := by
  have h : Desk.stem Access.fixed j.s + 1 ≤ Height.checks j.s * (54*j.s.P) :=
    a.space j.n
  have f := Height.header j.s a.scale
  have z : Height.checks j.s * (54*j.s.P) ≤ j.s.Q :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right (Height.checks j.s) 8)).trans f
  unfold Desk.stem at *
  omega

include ray on low room

theorem earlyDay : clockAt a j o i u + 5644 < j.s.compute := by
  have sz := Stage.patch_size (s:=j.s) room
  have dist := pitch_distance (s:=j.s) (n:=j.s.Q)
    (ray.strip.rows u ⟨le_rfl,le_self_add.trans ray.time⟩).2.1
    (by omega : j.s.Q/2 < j.s.Q) i on (by omega) (by omega)
  have low := low.1
  change 264*(stateRow j.r j.h o u (j.s.Q/2)).age.val ≤ j.s.plan.R*j.s.Q at low
  change (stateRow j.r j.h o u i).age.val + 5644 < j.s.compute
  have := (Ballot.margin j.s room).1
  have h : j.s.process = j.s.compute + j.s.compute := rfl
  have rate : j.s.plan.R*j.s.Q ≤ j.s.compute :=
    Nat.mul_le_mul_right j.s.Q ((Nat.le_mul_of_pos_left _ j.s.plan.positive).trans
      (Nat.le_mul_of_pos_right _ (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1))
  omega

theorem during (date : t ∈ Set.Icc u b) (old : j.s.compute ≤ clockAt a j o i t) :
    EarlyStrip.margin j u < t := by
  by_contra! c
  have st := Ballot.column ray.strip on ray.time
  have run : MemberRun j.A (Nineteen.place j.s o i) u t :=
    ⟨j.ground,date.1,fun y h => st.live y ⟨h.1,h.2.trans date.2⟩,
      fun y h => st.tests y ⟨h.1,h.2.trans date.2⟩⟩
  have drift := j.body_drift run (n:=2820) (by simpa only [Nat.cast_ofNat,EarlyStrip.margin] using c)
    (fun y h => Ballot.notCut ray.strip on ray.time y ⟨h.1,h.2.trans date.2⟩)
  change clockAt a j o i t ≤ clockAt a j o i u + 2*2820 + 2 at drift
  have := earlyDay a j ray on low room
  omega

end Field

end
end Gacs.Paper.Frontier.Caller

