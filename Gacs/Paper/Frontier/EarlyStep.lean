module

public import Gacs.Paper.Frontier.EarlyRise

/-! §§19–21. Prove reliability, early activation, and a local observation
invariant together, one floor at a time. The rule may use the established
facts on the current level to prove one cycle there. No step receives
its own higher-level conclusion as an input. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} {j : Stage p d}

variable (owner : Installation) (g : Goal) (j : Stage (owner.design g) g.val)

def evaluated :=
  Played (owner.design g).program (owner.frame g j.n) j.r j.h j.c j.M

theorem upReliable (ready : evaluated owner g j) :
    reliable (owner.design g).orbit j.trial (j.n+1) j.w := by
  have cfg := owner.uniformAt g j.n
  let p := owner.design g
  have a := Twenty.checks p.program (owner.frame g j.n) j.r j.h j.c j.M
    j.gridline j.ground.regular ready cfg.1 cfg.2 (p.wire j.n).standard rfl
    (p.M j.trial (j.n+1)) rfl rfl rfl rfl
  exact ⟨⟨a.regular,carry_scars p.orbit j.ok.1 (Nineteen.recorded p.qread j.w j.n)⟩,robust_checks _ _ a⟩

variable {owner g}

/-- The observation property can be specialized to the §19 early
exchange used by a neighbouring strip. It is required only within
the indicated certified run, with no global phase alignment. -/
theorem climbWith
    (seen : Stage (owner.design g) g.val → Prop)
    (base : ∀ j, j.n = 0 → seen j)
    (step : ∀ j, j.startBirth → seen j → evaluated owner g j)
    (cold : ∀ j, j.startBirth → seen j → evaluated owner g j → j.activated)
    (next : ∀ j, j.startBirth → seen j → evaluated owner g j →
      ∀ ok, seen (j.riseAfter ok))
    (trial : Trial (owner.design g).base g.val)
    (w : Sample (owner.design g).base) (initial : w ∈ SelfOrg.starts trial) (n : ℕ) :
    ∃ ok : reliable (owner.design g).orbit trial n w,
      let r : Stage (owner.design g) g.val := ⟨trial,n,w,initial,ok⟩
      r.startBirth ∧ seen r := by
  induction n with
  | zero =>
    let ok := SelfOrg.ground (owner.design g).orbit trial w
    exact ⟨ok,Stage.startFloor rfl,base _ rfl⟩
  | succ n ih =>
    obtain ⟨test,first,obs⟩ := ih
    let a : Stage (owner.design g) g.val := ⟨trial,n,w,initial,test⟩
    have played := step a first obs
    have good := upReliable owner g a played
    exact ⟨good,a.initialRise good played.exchange (cold a first obs played),
      next a first obs played good⟩

end Stage
end
end Gacs.Paper.Frontier
