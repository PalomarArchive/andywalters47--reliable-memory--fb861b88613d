module

public import Gacs.Paper.S17.Invoice

/-! 17.2 → Window.giver. All non-announcement donor checks follow from the free 268 periods at each scheduled step, with no added Purge hypotheses. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {Y : Set ℤ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q n : ℕ} {w : Purging A}
variable {o : ℤ} {rim : Rims s} {i : ℕ}

namespace DutyLine
variable {portal : Portal s A.M} (k : DutyLine f portal o rim a d)
    (turn : i < rim.length) (ready : workingAt A o rim a i) (gap : missingAt A o rim a i)
include k turn ready

include gap
/-- The exposed forward side is a genuine raw physical exposure
of the member, including when its nearest neighbor is masked. -/
theorem exposed_turn (l : rounds A a i ≤ b) (e : b ≤ rounds A a (i+1)) :
    anyExposed (readAt f (rim.point A o i) b) := by
  have dt := (earlier A a turn).trans k.enough
  have active := (k.member_life turn ready).live b ⟨l,e⟩
  have move := rim.can_aim turn (atCell A ⟨rim.point A o i,b⟩)
    (k.steady.aligned _ (rim.on_grid turn) b (le_self_add.trans l) (e.trans dt) active)
    active
  by_contra closed
  have siblings₀ := heardSibling active (fun h => move.2 (Or.inl ⟨active,h⟩)) closed
  exact k.unpaired turn ready gap l e (actual_pair k.actor k.ground
    ((k.member_life turn ready).tests b ⟨l,e⟩) (j:=rim.rightward) siblings₀).1

/-- A whole turn of service leaves a 268-period reserve. A blocked
donor would have been forced out in the first 267 of those periods. -/
theorem donor (fast : priorityKill f w) (l : rounds A a i + A.M.P.upper ≤ b)
    (e : b ≤ testedUntil A a i) :
    let y := f.repair (A.h (rim.point A o i) b)
    y.healing.val < healSpan ∧ y.decaying = false ∧
      ¬(y.doomed = true ∧ s.U - 2*s.Q < y.age.val) := by
  apply (k.member_life turn ready).free k.clock
    (fun _ h => k.exposed_turn turn ready gap h.1 h.2) fast l
  rw [advance_clock]
  exact add_le_add e (mul_le_mul_of_nonneg_right (by norm_num) zero_le)

end DutyLine

end
end Gacs.Paper.Seventeen
