module

public import Gacs.Paper.Frontier.ReachQuickGoal

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace Ignition
variable {p : Design} {d : ℝ}
theorem fresh {s : Level} (b : Bool) : Control.firstRead (Control.Natal.print s b) :=
  ⟨rfl,rfl,fun _ _ => (by decide : (Twelve.loaded Gap15.growDelay).val ≠ 1)⟩

theorem quick (j : Stage p d) (work : handover j.r j.h)
    (print : ∀ x t, j.startCapture x t → ∃ b : Bool,
      (p.cell (j.n+1) (content j.r.tracks (block j.s j.L j.h x t))).2 = Control.Natal.print j.s.next b)
    (ok : reliable p.orbit j.trial (j.n+1) j.w) : (j.riseAfter ok).startQuick := by
  intro x t date gate birth i
  have guard : Twenty.guarded j.r j.h x 0 true := gate 0 zero_le
    (date.trans (by rw [zero_add,two_mul];exact le_self_add))
  have safe : protectedReads j.r j.h :=
    fun _ _ => Nineteen.transparent j.r j.h j.gridline j.ground.regular work
  have hit := Stage.earlyFound j.r j.h j.gridline safe (p.wire j.n).standard guard date birth
  obtain ⟨b,eq⟩ := print x t ⟨date,gate,hit⟩
  let age := fun z : Control.D j.s.next =>
    if (z.req i).on then 0 else (z.req i).wait.val
  change age (p.cell (j.n+1) (decoded j.r j.h x t)).2 = creatingDelay
  have read := congrArg (fun z : j.U.S => (p.cell (j.n+1) z).2) hit.2.2.2
  exact (congrArg age (read.trans eq)).trans rfl

theorem printed : QuickGoal := by
  intro ink
  constructor
  · intro g j init seen work x t hit cap
    obtain ⟨b,eq⟩ := ink g j init seen work x t hit cap
    rw [eq]
    exact fresh b
  intro g j init seen work ok
  exact quick j work.exchange (fun x t h => ink g j init seen work x t h (captured work h)) ok

end Ignition

end
end Gacs.Paper.Frontier
