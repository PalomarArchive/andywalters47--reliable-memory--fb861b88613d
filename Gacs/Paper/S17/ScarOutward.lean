module

public import Gacs.Paper.S17.ScarCold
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

/-! §17.2. A reversal through age zero requires a real farther neighbor at the preceding terminal age. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

/-- For protecting an old shoulder, a commonOn age is needed only
in the outward direction. The opposite side can already be lost. -/
def outsideFits {s : Level} (u : Ten.Input (Control.S s)) :=
    ∀ r, u.adjacent r → Matched (Control.cells u).center ((Control.cells u).side r) r →
      Thirteen.ahead (Control.cells u).center ((Control.cells u).side r) →
      commonOn (Control.cells u).center ((Control.cells u).side r)

/-- Strict correction cannot wind backwards on a compatible
outward side, even if an arbitrary conflict remains inward. -/
theorem no_outward_reverse {s : Level} {i : Ten.Input (Control.S s)} (links : outsideFits i)
    (start : (Control.cells i).center.age.on = 0)
    (sync : Seventeen.moves (Control.pulseRead i) i.center.2.depth) :
    i.center.2.raise = true := by
  obtain ⟨j,_,_,_,both,_,rear,front,_⟩ := sync
  obtain ⟨r,_,h⟩ := outer_port (x:=(Control.cells i).center) (y:=(Control.cells i).side)
    (fun k => (both k).2)
  have up : 0 < jump i.center.2.raise (Control.cells i).center ((Control.cells i).side r) := by
    by_cases eq : r = j
    · subst r; exact front
    have e : r = !j := by cases r <;> cases j <;> simp_all
    rw [e]; exact lt_of_lt_of_eq (by decide : (0:ℤ) < 1) rear.symm
  have eq : (Control.cells i).center.age = ((Control.cells i).side r).age := by
    apply on_injective
    rcases links r (both r).1 (both r).2 h with ⟨_,l,_⟩|⟨b,_⟩
    · omega
    exact False.elim (lt_asymm h b)
  rw [jump,(offset_zero _ _).mpr eq,signed] at up
  split at up
  · assumption
  unfold Thirteen.ahead at h
  omega


/-- An active call on the old member, if it survives, increases
the ordinary age by at most one including possible Heal-sync. -/
theorem outward_height {p : Design} {d : ℝ} (j : Stage p d)
    {i : Ten.Input (Control.S j.s)} {z : Control.D j.s} (e : Control.Follows i z)
    (m : i.center.2.kind = .member) (links : outsideFits i)
    (_early : (Control.cells i).center.age.on < j.s.U-1)
    (k : z.kind = .member) : z.repair.age.on ≤ (Control.cells i).center.age.on + 1 := by
  have l : i.center.2.kind.live := by rw [m]; trivial
  rcases on_upper (j.unit_on e m k) with done|rev
  · exact done
  have wrong := (cut_offset (x:=z.repair.age.shown) (y:=(Control.cells i).center.age.shown) rev.2 rev.1).2
  rw [shown_offset] at wrong
  change offset (Control.cells i).center.age z.repair.age = -1 at wrong
  have live : z.kind.live := by rw [k]; trivial
  have age := congrArg Head.age (e.head live.1)
  rcases (e.survivor l live).2 with ⟨_,f⟩|⟨cut,_,f⟩
  · rw [f] at age
    change z.repair.age = Control.ageOut i at age
    rw [age,Control.ageOut] at wrong
    split at wrong
    · rw [Control.rephase] at wrong
      split at wrong
      · rename_i sync
        split at wrong
        · rw [adjusted,no_outward_reverse links rev.1 sync] at wrong
          exact False.elim (by revert wrong; decide)
        rw [(offset_zero _ _).mpr rfl] at wrong
        omega
      rw [(offset_zero _ _).mpr rfl] at wrong
      omega
    rw [Control.movement,Control.marchStep_eq] at wrong
    have inc := (march_amount (Control.cells i) i.center.2.marchWait).2.1
    exact False.elim ((not_le.mpr (show (-1:ℤ) < 0 by decide)) (wrong ▸ inc))
  rw [f] at age
  change z.repair.age = Control.zeroAge j.s at age
  have one := (cut_offset (x:=(Control.cells i).center.age) (y:=Control.zeroAge j.s) cut.1 rfl).1
  rw [age] at wrong
  exact False.elim (by have := one.symm.trans wrong; revert this; decide)


end Stage

end
end Gacs.Paper.Frontier

