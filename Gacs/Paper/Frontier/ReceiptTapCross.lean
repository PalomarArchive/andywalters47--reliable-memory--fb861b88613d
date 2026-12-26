module

public import Gacs.Paper.Frontier.WorkBandMoments

/-! §19.1. The chronological crossing at each Compute age, taken from the measured passage. It is the first appearance of that age, with arbitrary retry counts and arbitrary neighbouring phases. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

namespace Loading
open Systematic
namespace Recheck
variable {v : Live.Visit} {d y : ℕ} {H : Warp.Index} {f : Systematic.Action}

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Caller.Field
open Caller.Field (moment atPitch clockAt)
variable {both : Bool} (b : ReceiverSpan j o lo hi pivot both) (on : i < j.s.Q)
include b on

theorem tagCross :
    Arrived a j o lo hi i (j.s.compute+1) (moment a j o lo hi i (j.s.compute+1)) := by
  let d := j.s.compute+1
  have low : heightAt j o i lo < d-1 := by
    have := b.small on
    have := compute j.s b.room
    omega
  have high : d ≤ Ballot.ageAt j (Nineteen.place j.s o i) hi := b.past on
  have days : lo ≤ hi := le_self_add.trans b.time
  have cut : Caller.directed a j i (d-1) (fun _ => ()) (fun _ => ()) :=
    fun _ _ _ _ _ => by simp
  obtain ⟨q,v,edge,_⟩ := Caller.pick a j b.strip b.time le_rfl le_rfl days on cut low (by omega)
  have z : d-1+1 = d := by omega
  have f : ∃ v, Arrived a j o lo hi i d v :=
    ⟨v,⟨(edge.below.trans edge.call.before).le,edge.bound⟩,edge.new.trans z,
      q,edge.below,edge.call,congrArg Nat.succ edge.old |>.trans z⟩
  rw [Caller.Field.moment,dite_eq_left f]; exact f.choose_spec

end Recheck
end Loading
end
end Gacs.Paper.Frontier.WorkBand
