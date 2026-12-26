module

public import Gacs.Paper.S17.ShiftedLine

/-! 17.2 → 19.5. Apply one ordinary sweep in either direction. The false germ crossing cannot close the service interval. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}
namespace Window
variable (z : Window p d)

variable (reserve : Gap15.funded z.j.s) (r : z.lineAt)
    (source : z.sourceCheck) (port : z.portCheck) (free : z.freeCheck) (strip : z.stripCheck)
    (past : z.recoveryPast)
include reserve r source port free strip past

/-- Every service block uses the actual donor and the charged
member requests, including when the donor points inward. -/
theorem paid_front : Filled z.j.A z.e.left z.r z.a z.readyBy := by
  let k := z.front_duty reserve r past
  have c : Crossing z.j.A z.j.issuer z.j.portal z.e.left z.r z.a z.readyBy := by
    refine ⟨r.enough,r.kept,fun i h => (r.start.visible i h).mpr,fun _ => rfl,?_,?_,?_⟩
    · intro i h
      have q := earlier z.j.A z.a h
      rw [advance_clock] at q
      exact z.trial_zone past h (le_self_add.trans le_self_add)
        (le_self_add.trans (q.trans r.enough))
    · intro i h a m
      have within (t : Time) (l : preparedAt z.j.A z.a i ≤ t)
          (e : t ≤ testedUntil z.j.A z.a i) :=
        turn_range z.j.A z.a i l e
      refine ⟨k.offer_paid h a m,?_,?_,?_,?_,?_⟩
      · intro t l e
        refine k.deep h a m z.j.writesFace (le_trans ?_ l)
          (within t (le_self_add.trans l) e).2
        rw [preparedAt]
        gcongr
        norm_num
      · exact fun t l e => (k.rear_seen h a m (within t l e).1 (within t l e).2).1
      · exact fun t l e => (k.rear_seen h a m (within t l e).1 (within t l e).2).2
      · exact fun _ l e => k.unpaired h a m (le_self_add.trans l)
          (by rw [advance_clock]; exact e.trans le_self_add)
      intro b l e
      exact k.safe_late h a m (actualFast z.j) (actualStrict z.j).watch
        (actualReset z.j) z.j.writesFace l e
    intro i h m
    exact z.opposition source port free strip ⟨h,m,rfl⟩
  exact c.filled r.remnant z.j.fills z.j.writesFace (z.j.protocol reserve) r.enough le_rfl

end Window
end
end Gacs.Paper.Frontier
