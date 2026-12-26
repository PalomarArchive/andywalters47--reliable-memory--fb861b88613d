module

public import Gacs.Paper.S17.StoppedLine
public import Gacs.Paper.S17.LateTip
public import Gacs.Paper.Frontier.Restore

/-! 17.2 → Frontier.Healing. Use the real donor, 21 observed rear links and two physical clock records. No exclusions on their Finish or work-period crossings. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}
namespace Window
variable (z : Window p d)

/-- Retaining a member at the observation stop recovers its true
rear line by first receipt order, independently of the last age. -/
theorem old_line (removed : z.removed) (edges : z.oldEdges)
    (warm : z.warming) (age : z.ages) (live : z.retention)
    (address : z.addresses) (shoulder : z.shoulder)
    (old₀ : z.edgeClocks) (grant : z.grantClocks) :
    OrdinaryRim z.j.A z.j.pulse z.e.left z.r z.a z.b z.t := by
  have high : 3*z.j.M.P.upper ≤ z.a := by
    change 3*z.j.M.P.upper ≤ z.k.island+5700*z.j.M.P.upper
    exact le_trans (mul_le_mul_of_nonneg_right (by norm_num : (3 : Time) ≤ 5700) zero_le)
      le_add_self
  have duration : z.a ≤ z.t := le_self_add.trans (le_self_add.trans le_self_add)
  refine ⟨⟨?_,fun i iq m => address i iq z.a le_rfl duration m,edges⟩,
    ⟨z.j.ground,removed,edges,fun i l h => ⟨high,warm i l h⟩,age⟩,
    ⟨live,address⟩,le_self_add,le_self_add,⟨old₀,grant⟩⟩
  intro i iq
  refine ⟨?_,shoulder i iq⟩
  intro m
  by_contra! h
  exact removed _ h.1 h.2 m

/-- The actual priority and reset rules, applied to the same retained
line, resolve all five eligibility tests. In particular there is no
no-Finish condition on a sibling link here. -/
theorem donors (reserve : Gap15.funded z.j.s)
    (removed : z.removed) (edges : z.oldEdges)
    (warm : z.warming) (age : z.ages) (live : z.retention)
    (address : z.addresses) (shoulder : z.shoulder)
    (tests : z.rimChecks) (exposed₀ : z.exposure)
    (ends : ∀ i, i < z.r.length → ∀ u, rounds z.j.A z.a i ≤ u →
      u ≤ rounds z.j.A z.a (i+1) → Fourteen.guard z.j.M z.j.h
        (Seventeen.baseAt z.j.A z.e.left (z.r.behind i delta)) u true)
    (old₀ : z.edgeClocks) (grant : z.grantClocks) :
    z.paidBacking ∧ z.giver := by
  have r := z.old_line removed edges warm age live address shoulder old₀ grant
  let P := z.j.protocol reserve
  have far : ∀ i (hi : i < z.r.length) (ready : workingAt z.j.A z.e.left z.r z.a i)
      (m : missingAt z.j.A z.e.left z.r z.a i), ∀ {b}, rounds z.j.A z.a i ≤ b →
      b ≤ rounds z.j.A z.a (i+1) → rearLast z.j.A z.e.left z.r i b := by
    intro i hi ready m b l e
    have bd := e.trans ((earlier z.j.A z.a hi).trans r.enough)
    exact ⟨ends i hi b l e,fun inner => r.watched_last P hi (le_self_add.trans l) bd
      (ahead r.kept hi ready m l (bd.trans r.paid)) inner⟩
  have k : DutyLine z.j.fields z.j.portal z.e.left z.r z.a z.t := by
    refine ⟨z.j.ground,P,Control.releaseDelay,z.j.clearClock,actualLives z.j,
      r.kept,r.enough.trans r.paid,fun _ => rfl,tests,?_,?_,?_⟩
    · intro i hi ready m b l e
      exact exposed₀ i hi ready m b l e
    · intro i hi ready m b l e n short
      have bd := e.trans ((earlier z.j.A z.a hi).trans r.enough)
      exact r.watched_row P hi (le_self_add.trans l) bd
        (ahead r.kept hi ready m l (bd.trans r.paid)) short
    intro i hi ready m
    exact .inl (far i hi ready m)
  refine ⟨⟨fun _ h ready gap => k.rear h ready gap (far _ h ready gap),
    fun _ h ready gap => k.offer_paid h ready gap⟩,?_⟩
  intro i hi ready gap b l e
  exact k.safe_late hi ready gap (actualFast z.j) (actualStrict z.j).watch
    (actualReset z.j) z.j.writesFace l e

end Window
end
end Gacs.Paper.Frontier
