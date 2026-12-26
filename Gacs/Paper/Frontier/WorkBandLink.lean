module

public import Gacs.Paper.Frontier.WorkBandCapture

/-! A read moves one pitch towards the correct terminal and
strictly reduces the remaining distance. This also covers both
edge members without using the missing outer input. -/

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

namespace Ballots
variable {l : Eval.Lane}
variable (b : Stretch j o lo hi pivot) (eq : Equipped D.toTower v)
  (on : i < j.s.Q) (inRange : Eval.target j.s l < j.s.Q)

def nextPitch (i k : ℕ) := if i < k then i+1 else i-1

def hops (i k : ℕ) := i-k + (k-i)

theorem closer (q : i ≠ k) (h : i < n) (p : k < n) :
    nextPitch i k < n ∧ i ≤ nextPitch i k + 1 ∧ nextPitch i k ≤ i+1 ∧
    hops (nextPitch i k) k + 1 = hops i k := by
  unfold nextPitch hops;split <;> omega

include b on inRange

theorem toward (inside : u ∈ Set.Icc lo hi) (ne : i ≠ Eval.target j.s l) :
    (portsAt j o i u).side (heading D.toTower j.n (j.h (point j o i) u) l) =
      j.h (point j o (nextPitch i (Eval.target j.s l))) u := by
  have side : position D.toTower j.n (j.h (point j o i) u) = i := (b.identified on inside).2
  have loc : Gap15.near j.A (point j o i)
      (heading D.toTower j.n (j.h (point j o i) u) l) =
      point j o (nextPitch i (Eval.target j.s l)) := by
    unfold heading
    rw [side]
    change Gap15.near j.A (point j o i) (decide ((i:ℤ) < (Eval.target j.s l:ℤ))) = _
    unfold nextPitch
    split
    · rw [decide_eq_true (by omega)]
      exact (j.pitch_next o _).1
    rw [decide_eq_false (by omega)]
    obtain _|i := i
    · omega
    exact (j.pitch_next o _).2
  exact ((b.period 0).port on (closer ne on inRange).1 inside loc).1

theorem protectedAt (inside : u ∈ Set.Icc lo hi) :
    shield D.toTower j.n (portsAt j o i u) l := by
  intro diff
  have ne : i ≠ Eval.target j.s l := by
    intro eq
    apply diff
    exact (b.identified on inside).2.trans (congrArg Nat.cast eq)
  have move := toward b on inRange inside ne
  have target : (D.cell j.n (j.h (point j o (nextPitch i (Eval.target j.s l))) u)).2.kind = .member :=
    ((b.strip.rows u inside).2.2 _ (closer ne on inRange).1).2
  rw [←move] at target
  exact target

def bit (j : Stage D δ) (o : ℤ) (i : ℕ) (r : Fin 3) (l : Eval.Lane) (t : Time) :=
  held D.toTower j.n (j.h (point j o i) t) r l

def input (j : Stage D δ) (o : ℤ) (i : ℕ) (r : Fin 3) (l : Eval.Lane) (t : Time) :=
  copy D.toTower j.n (portsAt j o i t) r l

include eq

theorem transition (inside : u ∈ Set.Icc lo hi) (out : t ∈ Set.Icc lo hi)
    (step : Gap15.producedAt j.A (point j o i) u t) (r : Fin 3) :
    bit j o i r l t =
      if beginAge j.s r ≤ heightAt j o i u ∧ heightAt j o i u < endAge j.s r
      then input j o i r l u else bit j o i r l u := by
  have live : (D.cell j.n (j.h (point j o i) t)).2.kind.live := by
    have m : (D.cell j.n (j.h (point j o i) t)).2.kind = .member := (b.identified on out).1
    rw [m];decide
  have update := actual (P:=D.toTower) (n:=j.n) (i:=portsAt j o i u)
    (z:=j.h (point j o i) t) eq.rule step live r l (protectedAt b on inRange inside)
  change bit j o i r l t = if (Live.clock j.s (heightAt j o i u)).capture r.val then
      input j o i r l u else bit j o i r l u at update
  simpa only [active j.s r b.room] using update

end Ballots
end
end Gacs.Paper.Frontier.WorkBand
