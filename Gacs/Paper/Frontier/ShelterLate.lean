module

public import Gacs.Paper.Frontier.ShelterSource

/-! Carry an operand from any observed slot age through the
later local reset, without relying on a clean prefix. -/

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

namespace Loading.Adj
open Systematic
variable {c : Live.Visit} {d k h : ℕ}

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Caller.Field
variable (b : Passage j o lo hi pivot r) (on : i < j.s.Q)
include b on
theorem fromJob {h : ℕ} (early : heightAt j o i lo + 7000 < h)
    (after : j.s.compute ≤ h) (start : lo ≤ t) (order : t ≤ u) (before : u ≤ hi)
    (rise : h ≤ heightAt j o i t) :
    (Caller.bank a.frame j.n (atPitch a j o u i)).latch =
      (Caller.bank a.frame j.n (atPitch a j o t i)).latch := by
  let x := point j o i
  let read := fun z : j.L.S => (Caller.bank a.frame j.n z).latch
  have warm : EarlyStrip.margin j lo < t := by
    by_contra! near
    have lim := b.drift (k:=2820) on le_rfl start (order.trans before)
      (by rw [Nat.cast_ofNat];exact near)
    omega
  have alive := b.run on
  have life : MemberRun j.A x t u := ⟨j.ground,order,
    fun k h => alive.live _ ⟨start.trans h.1,h.2.trans before⟩,
    fun k h => alive.tests _ ⟨start.trans h.1,h.2.trans before⟩⟩
  obtain ⟨grid⟩ := PairGrid.build j.ground.regular.finite x x order
  have each (h : ℕ) (bound : h ≤ grid.n) :
      read (j.h x (grid.date h)) = read (j.h x t) := by
    induction h with
    | zero => rw [grid.first]
    | succ h ih =>
      have prev := Nat.le_of_succ_le bound
      apply Eq.trans _ (ih prev)
      by_cases stay : j.h x (grid.date (h+1)) = j.h x (grid.date h)
      · rw [stay]
      obtain ⟨w,act,eq⟩ := PairGrid.active (A:=j.A) grid life bound stay
      have lo' := (grid.point prev).1
      have top := (grid.point bound).2.1.trans before
      have e : heightAt j o i w = heightAt j o i (grid.date h) :=
        congrArg (fun z => (j.A.F z).age.val) eq
      have late := (rise.trans (b.strip.monotone on warm.le lo' ((grid.point prev).2.1.trans before))).trans_eq e.symm
      have begin' : lo < w := by
        by_contra! bad
        have same := act.held lo bad ((start.trans lo').trans_lt
          (grid.strict _ _ (Nat.lt_succ_self h) bound))
        have initial : heightAt j o i lo = heightAt j o i w :=
          congrArg (fun z => (j.A.F z).age.val) same
        have xx := early
        omega
      exact (preserved a j b on begin' top act (after.trans late)).trans (congrArg read eq)
  have finish := each _ le_rfl
  rw [grid.last] at finish
  exact finish

end Loading.Adj

end
end Gacs.Paper.Frontier.WorkBand
