module

public import Gacs.Paper.Uniform.LiveRandomPick

/-! §§19.7, 20.2. The address-zero source is the actual
coin field at a deterministic physical time. Its value is
stable throughout every possible sampling or relay call of
this clean third round. No assumption on later coins. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval

open Frontier
variable {s : Level} {p : Plan} {m : ℕ} {v : Literal p m} {d : Seed s}
    {x i : ℤ} {y : Wave.Triple s} {t : ℕ}

namespace Draw
variable {root : Turn.seat s.next x = 0}


theorem rawInput (v : Literal p m) (d : Seed s) (x : ℤ) (t : ℕ) :
    raw v d x t = d.coins t x := by
  change ((d.line v t) (x+0)).1 = _
  rw [add_zero]
  cases t <;> rw [Seed.line,Turn.Powered.run]; rfl

theorem paidSample (p : Plan) (s : Level) : first p s < through p s := by
  have a : Wave.inside s 0 := ⟨by decide,by have := (stages s).1;omega⟩
  have := sides _ _ a
  unfold first through together date beginAge;omega

variable (fund : Funded v (task y)) (seat : Turn.seat s.next x = 0)
include fund seat

private theorem cleanBefore (d : Seed s)
    (after : date s.next 0 (Wave.origin s.next 2) < t) (early : t ≤ first p s.next) :
    state v d x t = (false,false) := by
  have b := funded fund
  have l := (paidSample p s.next).trans (before b)
  have q := stages s.next
  have pos : 0 < Eval.unit s.next := by unfold Budget at b; omega
  induction t with
  | zero => omega
  | succ t ih =>
    have e : Wave.origin s.next 2 ≤ Wave.count s.next 0 t := by
      unfold Wave.count;unfold date at after;omega
    have f : Wave.count s.next 0 t ≤ pulse p s.next := by
      unfold Wave.count;unfold first date at early;unfold pulse at *;omega
    have u : Wave.count s.next 0 t < endAge p s.next := by unfold endAge beginAge;omega
    rw [stageStep fund seat e u (by omega)]
    rw [ite_eq_right (show ¬(Wave.count s.next 0 t = pulse p s.next ∧
      (state v d x t).1 = false ∧ first p s.next ≤ t) from fun h => (Nat.not_lt_of_ge h.2.2) early)]
    split
    · rfl
    apply ih _ (by omega)
    unfold Wave.count at *;unfold date;omega

theorem selected (d : Seed s) (t₁ : first p s.next < t)
    (early : Wave.count s.next 0 t < endAge p s.next)
    (paid : t ≤ 132*s.next.process) :
    state v d x t = (true,d.coins (first p s.next) x) := by
  have q := len p s.next
  have g := (stages s.next).1
  have pulseAfter : Wave.origin s.next 2 + Eval.unit s.next ≤ pulse p s.next := by unfold pulse;omega
  change first p s.next+1 ≤ t at t₁
  induction t, t₁ using Nat.le_induction with
  | base =>
    have e : Wave.origin s.next 2 ≤ Wave.count s.next 0 (first p s.next) := by
      unfold first date Wave.count;omega
    have u : Wave.count s.next 0 (first p s.next) < endAge p s.next := by
      unfold first date Wave.count;unfold endAge beginAge;omega
    have cleared := cleanBefore fund seat d (t := first p s.next)
      (by unfold first date pulse; omega) le_rfl
    rw [stageStep fund seat e u (by omega)]
    have atAge : Wave.count s.next 0 (first p s.next) = pulse p s.next := by
      unfold first date Wave.count;omega
    simp [atAge,cleared,rawInput,not_lt_of_ge pulseAfter]
  | succ t l ih =>
    have u : Wave.count s.next 0 t < endAge p s.next := by unfold Wave.count at *; omega
    have e : pulse p s.next ≤ Wave.count s.next 0 t := by unfold first date at l; unfold Wave.count;omega
    rw [stageStep fund seat (show Wave.origin s.next 2 ≤ Wave.count s.next 0 t by omega) u (by omega)]
    simp [ih u (by omega),show ¬ Wave.count s.next 0 t < Wave.origin s.next 2 + Eval.unit s.next by omega]

end Draw

end
end Gacs.Paper.Uniform.Live.Systematic
