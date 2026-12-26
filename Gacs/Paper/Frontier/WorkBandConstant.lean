module

public import Gacs.Paper.Frontier.WorkBandMoments

/-! §19.1. A quantity preserved by every physical call between two pitch ages is constant from arrival at the first through arrival at the second. The past read may precede its commit. -/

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
variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)
include b on
variable {α : Type}

theorem unchanged {read : j.L.S → α} (left : j.s.compute ≤ d) (right : y ≤ j.s.process)
    (law : Caller.Field.fixed a j o lo hi i d y read)
    (l : moment a j o lo hi i d ≤ t) (h : t ≤ moment a j o lo hi i y) (order : d ≤ y) :
    read (atPitch a j o t i) = read (Caller.Field.point a j o lo hi i d) := by
  let x := Nineteen.place j.s o i
  let start := moment a j o lo hi i d
  let P := fun z => read z = read (Caller.Field.point a j o lo hi i d)
  have first := cross a j b on left (order.trans right)
  have last := cross a j b on (left.trans order) right
  have warm := b.heated on first.date.1 first.date.2 (left.trans_eq first.atAge.symm)
  by_contra bad
  obtain ⟨m,after,end',sw,fail,past⟩ := firstExit (h:=j.h) (x:=x) (P:=P)
    j.ground.regular.right j.ground.regular.finite l rfl bad
  have mb := (end'.trans h).trans last.date.2
  obtain ⟨w,p⟩ := (Ballot.column b.strip on b.time).read_switch
    (first.date.1.trans_lt after) mb sw
  have low : lo < w := by
    by_contra! old
    have eq : j.h x start = j.h x lo :=
      (p.held start (old.trans first.date.1) after).trans (p.held lo old (first.date.1.trans_lt after)).symm
    have cl : clockAt a j o i start = heightAt j o i lo := congrArg (fun z => (j.A.F z).age.val) eq
    have sm := b.small on
    have sz := compute j.s b.room
    have a₀ : clockAt a j o i start = d := first.atAge
    omega
  have w₀ : start ≤ w := by
    by_contra! rb
    have eq : clockAt a j o i start = heightAt j o i w :=
      congrArg (fun z => (j.A.F z).age.val) (p.held start rb.le after)
    exact rb.not_ge (beforeAt a j b on left (order.trans right) ⟨low.le,p.before.le.trans mb⟩
      (first.atAge.symm.trans eq).le)
  have w₁ : d ≤ heightAt j o i w := first.atAge.symm.le.trans
    (b.strip.monotone on warm.le w₀ (p.before.le.trans mb))
  have w₂ : heightAt j o i w < y := by
    by_contra! wrong
    exact ((p.before.trans_le end').trans_le h).not_ge
      (beforeAt a j b on (left.trans order) right ⟨low.le,p.before.le.trans mb⟩ wrong)
  exact fail ((law w m low mb p w₁ w₂).trans (past w w₀ p.before))

theorem unaltered {read : j.L.S → α} (left : j.s.compute ≤ d) (right : y ≤ j.s.process)
    (order : d ≤ y) (law : Caller.Field.fixed a j o lo hi i d y read) :
    read (Caller.Field.point a j o lo hi i y) = read (Caller.Field.point a j o lo hi i d) :=
  unchanged a j b on left right law (ordered a j b on left right order) le_rfl order

end Recheck
end Loading

end
end Gacs.Paper.Frontier.WorkBand
