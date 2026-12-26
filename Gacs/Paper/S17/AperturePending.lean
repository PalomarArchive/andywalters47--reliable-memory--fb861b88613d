module

public import Gacs.Paper.S17.ApertureCalm
public import Gacs.Paper.S17.RidgeStay

/-! §17.2. A pending read cannot advance a cold fresh member before its March counter. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
open Control

/-- A surviving unpinned member whose clock has just loaded
cannot move even if its opposite peer has not appeared yet. -/
theorem cold_fixed {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s}
    (h : Follows i z) (l : i.center.2.kind = .member) (m : z.kind = .member)
    (free : i.center.2.repair.frozen.val = 0) (rich : 3 < i.center.2.marchWait.val) :
    z.repair.age = i.center.2.repair.age := by
  have live : z.kind.live := by rw [m];trivial
  have age := congrArg Head.age (h.head live.1)
  rcases (h.survivor (by rw [l]; trivial) live).2 with ⟨_,e⟩|⟨f,k,_⟩
  · rw [e] at age
    change z.repair.age = ageOut i at age
    have steady : ¬(i.center.2.kind = .member ∧ (cells i).center.frozen.val ≠ 0) :=
      fun e => e.2 free
    rw [ageOut, ite_eq_right steady,movement,marchStep_eq] at age
    have same : (Thirteen.march (cells i) i.center.2.marchWait).1 = (cells i).center :=
      by_contradiction (fun bad => by have := ((Thirteen.moves _ _).mp bad).1;omega)
    change z.repair.age = (Thirteen.march (cells i) i.center.2.marchWait).1.age at age
    rw [same] at age
    exact age
  have alive : (cells i).center.doomed = false :=
    Bool.eq_false_iff.mpr (fun h => k (.inl h))
  have := f.2.2.2.2.2.1 l alive
  omega
end Stage

end
end Gacs.Paper.Frontier
