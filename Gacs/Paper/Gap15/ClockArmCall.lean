module

public import Gacs.Paper.Gap15.ClockExtinct
public import Gacs.Paper.Control.Ancestry

/-! G · §16.4 → §20.2. An actual extension birth copies a positive age even from a latent cell with corrupted fields. A continuing extension can only age forward. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


open Control (Follows cells)
open scoped Control
variable {d : Control.D s} {w : Ten.Input (Control.S s)}

theorem arm_formed (call : Follows w d) (silent : w.center.2.kind = .latent)
    (live : d.kind.live) (ng : d.kind ≠ .germ) (out : d.kind ≠ .member) :
    0 < d.repair.age.val := by
  obtain ⟨b,c,i,rule,_,_,_,_,eq⟩ := call.nongerm silent live ng
  have zz : d.kind = c := congrArg (fun y : Cell s => y.kind) eq
  obtain ⟨g,_,take⟩ := rule.2.2.resolve_left (fun h => out (zz.trans h.1))
  have pos : 0 < ((Control.front w).side (!(!b))).age.val := by
    cases g
    · exact take.2.1
    exact lt_of_le_of_lt (Nat.zero_le _) take.2.1.1
  rw [Bool.not_not] at pos
  change 0 < d.repair.toCell.age.val
  rw [eq]
  exact pos

theorem arm_forward (call : Follows w d) (old : w.center.2.kind.live)
    (live : d.kind.live) (out : d.kind ≠ .member) :
    w.center.2.kind = d.kind ∧ (cells w).center.addr = d.repair.addr ∧
      (cells w).center.age.val ≤ d.repair.age.val := by
  obtain ⟨_,kind,addr,age⟩ := arm_motion call old live out
  refine ⟨kind,addr,?_⟩
  rw [← age,Control.movement,Control.marchStep]
  dsimp only
  split
  · rename_i m
    rw [(plus_age m.2.2.1).1]
    exact Nat.le_succ _
  exact le_rfl

end
end Gacs.Paper.Frontier
