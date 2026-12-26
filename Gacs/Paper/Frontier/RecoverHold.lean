module

public import Gacs.Paper.Frontier.RecoverDates

/-! §19.1. The call law suffices for every staggered observation, at any placement of the physical gate inside the Compute window. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading.Serving
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Live.Recover
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
variable {lowAge highAge : ℕ}
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

variable {α : Type}

def fixed (j : Stage D δ) (o : ℤ) (lo hi : Time) (i start finish : ℕ) (read : j.L.S → α) :=
  ∀ q v, lo < q → v ≤ hi → PhysicalRead j.A (point j o i) q v →
    start ≤ heightAt j o i q → heightAt j o i q < finish →
      read (j.h (point j o i) v) = read (j.h (point j o i) q)

def pin (j : Stage D δ) (k : ℕ) (z : j.L.S) := (Caller.bank D.toTower j.n z).narrow k

variable {c : ℕ → ℕ → Time} {d y : ℕ} (b : Deck j o lo hi pivot lowAge)
    (dates : Bounded j o lo hi c lowAge highAge) (on : i < j.s.Q)
include b dates on

theorem unchanged {read : j.L.S → α} (left : lowAge ≤ d) (right : y ≤ highAge)
    (law : fixed j o lo hi i d y read)
    (l : c i d ≤ t) (h : t ≤ c i y) (order : d ≤ y) :
    read (j.h (point j o i) t) = read (j.h (point j o i) (c i d)) := by
  let x := Nineteen.place j.s o i
  let start := c i d
  let P := fun z => read z = read (j.h (point j o i) (c i d))
  have first := dates.cut i on _ left (order.trans right)
  have last := dates.cut i on _ (left.trans order) right
  have warm := b.heated on first.1.1 first.1.2 (left.trans_eq first.2.1.symm)
  by_contra bad
  obtain ⟨m,after,end',sw,fail,past⟩ := firstExit (h:=j.h) (x:=x) (P:=P)
    j.ground.regular.right j.ground.regular.finite l rfl bad
  have mb := (end'.trans h).trans last.1.2
  obtain ⟨w,p⟩ := (Ballot.column b.strip on b.time).read_switch
    (first.1.1.trans_lt after) mb sw
  have low : lo < w := by
    by_contra! old
    have eq : j.h x start = j.h x lo :=
      (p.held start (old.trans first.1.1) after).trans (p.held lo old (first.1.1.trans_lt after)).symm
    have cl : heightAt j o i start = heightAt j o i lo := congrArg (fun z => (j.A.F z).age.val) eq
    have sm := b.small on
    have a₀ : heightAt j o i start = d := first.2.1
    omega
  have w₀ : start ≤ w := by
    by_contra! rb
    have eq : heightAt j o i start = heightAt j o i w :=
      congrArg (fun z => (j.A.F z).age.val) (p.held start rb.le after)
    exact rb.not_ge (beforeAt b dates on left (order.trans right) ⟨low.le,p.before.le.trans mb⟩
      (first.2.1.symm.trans eq).le)
  have w₁ : d ≤ heightAt j o i w := first.2.1.symm.le.trans
    (b.strip.monotone on warm.le w₀ (p.before.le.trans mb))
  have w₂ : heightAt j o i w < y := by
    by_contra! wrong
    exact ((p.before.trans_le end').trans_le h).not_ge
      (beforeAt b dates on (left.trans order) right ⟨low.le,p.before.le.trans mb⟩ wrong)
  exact fail ((law w m low mb p w₁ w₂).trans (past w w₀ p.before))

theorem unaltered {read : j.L.S → α} (left : lowAge ≤ d) (right : y ≤ highAge)
    (order : d ≤ y) (law : fixed j o lo hi i d y read) :
    read (j.h (point j o i) (c i y)) = read (j.h (point j o i) (c i d)) :=
  unchanged b dates on left right law (ordered b dates on left right order) le_rfl order

end
end Gacs.Paper.Frontier.WorkBand.Loading.Serving
