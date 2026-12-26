module

public import Gacs.Paper.S17.HighCapture

/-! §14.23 → §16.4. At address zero a pending correction cannot restore the previous age. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- The left end has no possible matched member on its
left. This uses both address and adjacency tests even if the
site beyond it is occupied by an unrelated member. -/
theorem zero_unmoved {s : Level} (w : Ten.Input (Control.S s))
    (endpoint : Twelve.index w.center.2.repair.toHead = 0) (m : Bool → Depth) :
    ¬Seventeen.moves (Control.pulseRead w) m := by
  rintro ⟨k,h⟩
  have q := (h.2.2.2.1 false).2
  have here := q.this.2
  have idx : Twelve.index (Control.pulseRead w).center.toHead = 0 := endpoint
  unfold Twelve.index at idx
  rw [Int.emod_eq_of_lt here.1 here.2] at idx
  have other := q.that.2.1
  rw [q.next,idx] at other
  exact absurd other (by decide)

/-- The only other writers are March and Finish. Both obey the
ordinary upward bound, even across a reset. -/
theorem zero_age {s : Level} {w : Ten.Input (Control.S s)} {z : Control.D s}
    (l : w.center.2.kind = .member) (m : z.kind = .member)
    (endpoint : Twelve.index w.center.2.repair.toHead = 0)
    (h : Control.Follows w z) :
    z.repair.age.val ≤ w.center.2.repair.age.val+1 := by
  have live : z.kind.live := by rw [m]; trivial
  have age := congrArg Head.age (h.head live.1)
  rcases (h.survivor (by rw [l]; trivial) live).2 with ⟨_,e⟩|⟨_,_,e⟩
  · rw [e] at age
    change z.repair.age = Control.ageOut w at age
    change z.repair.age.val ≤ (Control.cells w).center.age.val+1
    rw [age,Control.ageOut]
    split
    · rw [Control.rephase,ite_eq_right (zero_unmoved w endpoint _)]
      omega
    rw [Control.movement,Control.marchStep_eq]
    have a := march_amount (Control.cells w) w.center.2.marchWait
    dsimp only at a
    change (march (Control.cells w) w.center.2.marchWait).1.age.val ≤ _
    omega
  rw [e] at age
  have z₀ : z.repair.age.val = 0 := congrArg Fin.val age
  rw [z₀]
  omega

end Stage

end
end Gacs.Paper.Frontier
