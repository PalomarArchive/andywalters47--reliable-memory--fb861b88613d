module

public import Gacs.Paper.S17.FinalChange
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2. Derive the signed clock step for every observed surviving output. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal Control
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
namespace Chain
open RecoveryWindow
variable {r : Rims j.s} {dir : Bool} {n : ℕ} {u : Time}


/-- The two successive decision gates produce a correction exactly
when the signal is active and both paid clocks authorize it. -/
private theorem split_update (P Q : Prop) [Decidable P] [Decidable Q] {α : Type} (a b : α) :
    (if P then if Q then a else b else b) = (if P ∧ Q then a else b) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp,hq]

namespace Duel
variable (q : Duel j x k a b)
include q

/-- Exact integer-height output of one real write. There is no
remaining March term once the existing mark is visible. -/
theorem produced (r : Bool) (le : n ≤ 20) (late : a+2772*j.s.high ≤ u)
    (time : u ≤ t) (stop : t ≤ b)
    (op : producedAt j.A (pointAt j x k r n) u t) :
    let active := moves (signal j x k r n u) (j.readControl (pointAt j x k r n) u).center.2.depth ∧
      Control.permitted (j.readControl (pointAt j x k r n) u)
    (active → up j x k a r t n = up j x k a r u n+2) ∧
    (¬active → up j x k a r t n = up j x k a r u n) := by
  let y := pointAt j x k r n
  have w := j.physical (atTime j.h u) y _ op
  have l : a ≤ u := le_self_add.trans late
  have first : u ∈ Set.Icc a b := ⟨l,time.trans stop⟩
  have last : t ∈ Set.Icc a b := ⟨l.trans time,stop⟩
  have on := Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 44)).2
  have run := q.life _ on
  have exposed := q.marked_at r le late first.2
  have lock : (signal j x k r n u).center.frozen.val ≠ 0 := by
    have := exposed.1
    unfold points at this
    split at this <;> omega
  have eq : (plate j x t (tooth k r n)).age = Control.rephase (j.readControl y u) :=
    frozen_age w (run.live u first) (run.live t last) lock
  rw [Control.rephase,split_update] at eq
  change (plate j x t (tooth k r n)).age =
    if moves (signal j x k r n u) (j.readControl y u).center.2.depth ∧ Control.permitted (j.readControl y u) then
      adjust (plate j x u (tooth k r n)).age (sign (signal j x k r n u).center.raise)
    else (plate j x u (tooth k r n)).age at eq
  dsimp only
  unfold up
  rw [q.placed _ on last,q.placed _ on first]
  constructor
  · intro active
    rw [ite_eq_left active,exposed.2] at eq
    have jump := age_move q.range (q.low u first _ on) (q.low t last _ on) _ eq
    cases e : resolve j x k a r <;> rw [e] at jump <;> simp [signed,sign] at jump ⊢ <;> omega
  intro off
  rw [ite_eq_right off] at eq
  rw [eq]
end Duel
end Chain
end Stage

end
end Gacs.Paper.Frontier

