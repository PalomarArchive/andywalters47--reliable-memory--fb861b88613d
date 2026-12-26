module

public import Gacs.Paper.Frontier.WorkBandDoor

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
variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)
include b on

theorem cross (left : j.s.compute ≤ d) (right : d ≤ j.s.process) :
    Arrived a j o lo hi i d (moment a j o lo hi i d) := by
  have low : heightAt j o i lo < d-1 := by
    have := b.small on
    have := compute j.s b.room
    omega
  have high := Ballot.above b.strip on b.room b.late b.time
  have days : lo ≤ hi := le_self_add.trans b.time
  have cut : Caller.directed a j i (d-1) (fun _ => ()) (fun _ => ()) :=
    fun _ _ _ _ _ => by simp
  obtain ⟨q,v,edge,_⟩ := Caller.pick a j b.strip b.time le_rfl le_rfl days on cut low (by omega)
  have z : d-1+1 = d := by omega
  have f : ∃ v, Arrived a j o lo hi i d v :=
    ⟨v,⟨(edge.below.trans edge.call.before).le,edge.bound⟩,edge.new.trans z,
      q,edge.below,edge.call,congrArg Nat.succ edge.old |>.trans z⟩
  rw [Caller.Field.moment,dite_eq_left f]; exact f.choose_spec

theorem beforeAt (left : j.s.compute ≤ d) (right : d ≤ j.s.process)
    (dt : t ∈ Set.Icc lo hi) (h : d ≤ heightAt j o i t) :
    moment a j o lo hi i d ≤ t := by
  by_contra! earlier
  have edge := cross a j b on left right
  obtain ⟨q,_,rose,old⟩ := edge.rose
  by_cases x : t ≤ q
  · have warm := b.heated on dt.1 dt.2 (left.trans h)
    have endAt := (rose.before.le.trans edge.date.2)
    have up : heightAt j o i t ≤ clockAt a j o i q := b.strip.monotone on warm.le x endAt
    omega
  have same : heightAt j o i t = clockAt a j o i q :=
    congrArg (fun z => (j.A.F z).age.val) (rose.held t (le_of_not_ge x) earlier)
  omega

theorem ordered (left : j.s.compute ≤ d) (right : y ≤ j.s.process) (order : d ≤ y) :
    moment a j o lo hi i d ≤ moment a j o lo hi i y := by
  have edge := cross a j b on (left.trans order) right
  exact beforeAt a j b on left (order.trans right) edge.date (order.trans_eq edge.atAge.symm)

end Recheck
end Loading

end
end Gacs.Paper.Frontier.WorkBand
