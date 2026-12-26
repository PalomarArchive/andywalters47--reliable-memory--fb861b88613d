module

public import Gacs.Paper.Frontier.CallerAnswer
public import Gacs.Paper.Uniform.LiveCallerBasis

/-! §19.11. Induct on physical switches, allowing stationary clocks
and asynchronous neighbours. No call can skip an intermediate scheduled age. -/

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
variable (on : i < j.s.Q)

variable {P₀ : j.L.S → Prop}
def moves (o : ℤ) (u b : Time) (i start finish : ℕ) (P₀ : j.L.S → Prop) :=
  ∀ q v, u < q → v ≤ b → PhysicalRead j.A (Nineteen.place j.s o i) q v →
    start ≤ clockAt a j o i q → clockAt a j o i q < finish →
      clockAt a j o i q ≤ clockAt a j o i v → clockAt a j o i v ≤ clockAt a j o i q + 1 →
      P₀ (atPitch a j o q i) → P₀ (atPitch a j o v i)

include ray on

theorem noJump (lo : u < q) (hi : v ≤ b)
    (call : PhysicalRead j.A (Nineteen.place j.s o i) q v)
    (left : j.s.process ≤ clockAt a j o i q) (right : clockAt a j o i q < Live.Caller.due j.s) :
    clockAt a j o i v ≤ clockAt a j o i q+1 := by
  let n := clockAt a j o i q + 1
  by_contra! jump
  have d : due j.s n := ⟨left.trans (Nat.le_succ _),right⟩
  have dueDate := entry a j ray on d
  have l : q < moment a j o u b i n := by
    by_contra! no
    have e := increasing a j ray on dueDate.date.1 no (call.before.le.trans hi)
      (d.1.trans (dueDate.atAge.symm.le.trans (Nat.le_succ _)))
    rw [dueDate.atAge] at e
    exact (Nat.lt_succ_self _).not_ge e
  have h := compare a j ray on d ⟨lo.le.trans call.before.le,hi⟩ jump.le
  rcases h.eq_or_lt with e|f
  · rw [←e,dueDate.atAge] at jump
    exact (lt_irrefl _ jump)
  have e : clockAt a j o i (moment a j o u b i n) = clockAt a j o i q :=
    congrArg (height a j) (call.held _ l.le f)
  rw [dueDate.atAge] at e
  omega

theorem transition (c : due j.s start) (e : due j.s finish)
    (step : moves a j o u b i start finish P₀)
    (init : P₀ (point a j o u b i start))
    (l : moment a j o u b i start ≤ t) (h : t ≤ moment a j o u b i finish) :
    P₀ (atPitch a j o t i) := by
  let x := Nineteen.place j.s o i
  let date := moment a j o u b i start
  have first := entry a j ray on c
  have last := entry a j ray on e
  by_contra bad
  obtain ⟨m,after,end',sw,fail,past⟩ := firstExit (h:=j.h) (x:=x) (P:=P₀)
    j.ground.regular.right j.ground.regular.finite l init bad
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
  exact fail (step w m u₀ mb p w₁ w₂
    (increasing a j ray on u₀.le p.before.le mb ((c.1.trans w₁).trans (Nat.le_succ _)))
    (noJump a j ray on u₀ mb p (c.1.trans w₁) (w₂.trans_le e.2)) (past w w₀ p.before))

end Field

end
end Gacs.Paper.Frontier.Caller

