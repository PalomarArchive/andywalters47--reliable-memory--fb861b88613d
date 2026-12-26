module

public import Gacs.Paper.Frontier.Queries
public import Gacs.Paper.S17.PaidDate

/-! G → §20.2. A continuing member with a clear Frozen pointer pays for its actual change in age. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {r t u v : Time}

/-- On each observed cold update the signed progress dominates the
ordinary age difference, also when Finish wraps. The real March timer
pays for the update without any excess. -/
theorem price_update {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s}
    (step : Control.Follows i z) (old : i.center.2.kind = .member)
    (now : z.kind = .member) (free : (Control.cells i).center.frozen.val = 0) :
    let a := i.center.2.repair.age
    let b := z.repair.age
    excess a b i.center.2.marchWait z.marchWait = 0 ∧
      (b.val:ℤ)-a.val ≤ offset a b := by
  dsimp only
  rcases cold_price step old now free with h | ⟨age,timer⟩
  · refine ⟨h.no_cost,?_⟩
    rcases h with ⟨l,⟨eq,_⟩|⟨k,_⟩⟩
    · rw [eq,(offset_zero _ _).mpr rfl,sub_self]
    rw [(cut_offset l k).1]
    omega
  rw [←age,←timer]
  refine ⟨Seventeen.no_cost (Control.cells i) _,?_⟩
  generalize e : Control.cells i = c
  have a : i.center.2.repair.age = c.center.age := by rw [←e]; rfl
  rw [a]
  change ((march c _).1.age.val:ℤ) - c.center.age.val ≤ Fourteen.offset c.center.age (march c _).1.age
  simp only [march]
  split
  · rename_i g
    have inc := (plus_age g.2.2.1).1
    have big := stages s
    rw [direct_offset _ _ (by omega) (by omega)]
  rw [(offset_zero _ _).mpr rfl,sub_self]


/-- An outstanding read may have started before the traced interval.
Consecutive switches identify its old letter even in this case. -/
theorem cold_step (run : MemberRun j.A x u v) (step : Seven.nextSwitch j.h x u v)
    (ice : (j.A.F (j.h x u)).frozen.val = 0) :
    let i : Event := ⟨x,u⟩
    let k : Event := ⟨x,v⟩
    excess (ageAt j.A i) (ageAt j.A k) (timerAt j.A j.c.wait i)
        (timerAt j.A j.c.wait k) = 0 ∧
      ((ageAt j.A k).val:ℤ)-(ageAt j.A i).val ≤ ageStep j.A i k := by
  have reg := j.ground.regular
  obtain ⟨r,sw,next,_⟩ := Thirteen.prior reg.finite (zero_le.trans_lt step.1) step.2.1
  have ru : r ≤ u := le_of_not_gt fun h => next.1.not_ge (step.2.2 r h sw)
  have held : j.h x u = j.h x r := throughout reg.right next ru step.1
  have seen : j.M.L.present (j.h x r) := by
    rw [←held]
    exact (j.ground.letters _ (run.active ⟨le_rfl,run.first⟩)).1
  obtain ⟨w,_,_,_,eq,produced⟩ := Fourteen.observation j.ground.tests reg.right
    reg.finite sw next seen (run.tests _ ⟨run.first,le_rfl⟩)
  have old : j.h x w = j.h x u := eq.trans held.symm
  have rule := j.physical (atTime j.h w) x (j.h x v) produced
  have pay := price_update rule (by
      change (j.A.F (j.h x w)).kind = .member
      rw [old]
      exact run.live _ ⟨le_rfl,run.first⟩)
    (run.live _ ⟨run.first,le_rfl⟩) (by
      change (j.A.F (j.h x w)).frozen.val = 0
      rwa [old])
  change excess (j.A.F (j.h x w)).age (j.A.F (j.h x v)).age
      (j.c.wait (j.h x w)) (j.c.wait (j.h x v)) = 0 ∧
    ((j.A.F (j.h x v)).age.val:ℤ)-(j.A.F (j.h x w)).age.val ≤
      Fourteen.offset (j.A.F (j.h x w)).age (j.A.F (j.h x v)).age at pay
  rw [old] at pay
  exact pay


end Stage
end
end Gacs.Paper.Frontier
