module

public import Gacs.Paper.Frontier.BankClock
public import Gacs.Paper.Frontier.CallerMoment

/-! §§16.4,19.11. A component untouched by all actual calls at ages in [start,finish) has the same value even at an intermediate real date. Calls whose old reading straddles the lower endpoint are handled from the dwell itself. -/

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

def fixed {α : Type} (o : ℤ) (u b : Time) (i start finish : ℕ) (read : j.L.S → α) :=
  ∀ q v, u < q → v ≤ b → PhysicalRead j.A (Nineteen.place j.s o i) q v →
    start ≤ clockAt a j o i q → clockAt a j o i q < finish →
      read (atPitch a j o v i) = read (atPitch a j o q i)

variable (on : i < j.s.Q)
include ray on

theorem earlier (c : due j.s n) (d : due j.s k) (lt : n ≤ k) :
    moment a j o u b i n ≤ moment a j o u b i k :=
  compare a j ray on c (entry a j ray on d).date (lt.trans_eq (entry a j ray on d).atAge.symm)

theorem quiet {α : Type} {read : j.L.S → α} (c : due j.s start) (e : due j.s finish)
    (stay : fixed a j o u b i start finish read)
    (l : moment a j o u b i start ≤ t) (h : t ≤ moment a j o u b i finish) :
    read (atPitch a j o t i) = read (point a j o u b i start) := by
  let x := Nineteen.place j.s o i
  let date := moment a j o u b i start
  let P := fun y => read y = read (point a j o u b i start)
  have first := entry a j ray on c
  have last := entry a j ray on e
  by_contra bad
  obtain ⟨m,after,end',sw,fail,past⟩ := firstExit (h:=j.h) (x:=x) (P:=P)
    j.ground.regular.right j.ground.regular.finite l rfl bad
  have mb := (end'.trans h).trans last.date.2
  obtain ⟨w,p⟩ := (Ballot.column ray.strip on ray.time).read_switch
    (first.date.1.trans_lt after) mb sw
  have u₀ : u < w := by
    by_contra! old
    have eq : j.h x date = j.h x u :=
      (p.held date (old.trans first.date.1) after).trans (p.held u old (first.date.1.trans_lt after)).symm
    have cl : clockAt a j o i date = clockAt a j o i u := congrArg (height a j) eq
    have low := ray.low i on
    have a₀ : clockAt a j o i date = start := first.atAge
    have := c.1;omega
  have w₀ : date ≤ w := by
    by_contra! rb
    have eq : clockAt a j o i date = clockAt a j o i w := congrArg (height a j) (p.held date rb.le after)
    exact rb.not_ge (compare a j ray on c ⟨u₀.le,p.before.le.trans mb⟩ (first.atAge.symm.trans eq).le)
  have w₁ : start ≤ clockAt a j o i w := first.atAge.symm.le.trans
    (increasing a j ray on first.date.1 w₀ (p.before.le.trans mb)
      (c.1.trans (first.atAge.symm.le.trans (Nat.le_succ _))))
  have w₂ : clockAt a j o i w < finish := by
    by_contra! wrong
    exact ((p.before.trans_le end').trans_le h).not_ge
      (compare a j ray on e ⟨u₀.le,p.before.le.trans mb⟩ wrong)
  exact fail ((stay w m u₀ mb p w₁ w₂).trans (past w w₀ p.before))

theorem endValue {α : Type} {read : j.L.S → α} (c : due j.s start) (e : due j.s finish)
    (before : start ≤ finish) (stay : fixed a j o u b i start finish read) :
    read (point a j o u b i finish) = read (point a j o u b i start) :=
  quiet a j ray on c e stay (earlier a j ray on c e before) le_rfl

end Field

end
end Gacs.Paper.Frontier.Caller

