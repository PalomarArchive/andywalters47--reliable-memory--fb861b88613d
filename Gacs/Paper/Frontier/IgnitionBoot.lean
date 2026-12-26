module

public import Gacs.Paper.Frontier.Ignition

/-! §§19–21. Start the upper cycle on an actual lower capture. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Ignition
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {x : ℤ} {t : Time}


/-- On an initial capture the current upper observation is a
switch from vacancy. The established lower handover excludes a
conflict in the lookback. It therefore meets the same entry test
as an ordinary period. No assumption about the next period. -/
theorem captured (work : Stage.evaluated Assembly.receiver g j)
    (hit : j.startCapture x t) : WorkBand.Cycle.Entry j x t := by
  obtain ⟨date,gate,before,alive,left,read⟩ := hit
  have safe : protectedReads j.r j.h :=
    fun _ _ => Nineteen.transparent j.r j.h j.gridline j.ground.regular work.exchange
  have bound : t ≤ 0+2*j.s.next.high := by
    rw [zero_add,two_mul]
    exact date.trans le_self_add
  have guard : Twenty.guarded j.r j.h x 0 true := gate 0 zero_le bound
  have sw : switch (decoded j.r j.h) x t := by
    refine .inr ⟨_,left,?_⟩
    intro eq
    exact (congrArg j.U.L.present eq).mp alive j.U.L.vacancy.empty
  obtain ⟨grab,_,_⟩ := capture_at_switch j.r j.h j.gridline alive sw
    (read_prior j.r j.h safe guard zero_le bound)
  exact ⟨grab,before.2.1,(congrArg j.U.L.present read).mp alive⟩

/-- The boot pin supplies exactly the old activation input at
the first captured block. The physical firstRead proof remains. -/
theorem activate (h : boot) : tape :=
  fun g j early seen work x t hit => h g j early seen work x t hit (captured work hit)

theorem onEntry (h : tape) : boot :=
  fun g j early seen work x t hit _ => h g j early seen work x t hit

end
end Gacs.Paper.Frontier.Ignition
