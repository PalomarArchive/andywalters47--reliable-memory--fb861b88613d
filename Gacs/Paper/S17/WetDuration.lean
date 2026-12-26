module

public import Finish.Opening
public import Finish.Plain
public import Gacs.Paper.S17.PatchLate

/-! §§16.4–17.2 → §20.2. Completed-pair lower duration from one local healing obligation. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace Closed
variable (e : j.Closed)

/-- From a genuine pair, the funded scale and guarded handover,
a single local restoration of a warm ordinary row suffices for
the lower clock. The low and late readings, the column over
the removed island and its two pulse tests are all derived.
Relight is still an explicit assumption on actual struck rows. -/
theorem wet_duration (room : 400000000 ≤ j.s.plan.R) (safe : handover j.r j.h)
    (repair : e.window.Relight) : Nonempty (Fast j.r j.h j.c j.M e.u e.v) := by
  have grid := Nineteen.grid p.qread j.w j.n
  have visible : Twenty.protectedReads j.r j.h :=
    fun _ _ => transparent j.r j.h grid j.ground.regular safe
  have first := captured_first grid visible e.centered.1 e.centered.2
  obtain ⟨a,eq⟩ := e.window.window_start (e.window.opening_of_capture first)
  obtain ⟨k,site,shield⟩ := e.window.select_patch room eq.ge
  have paid {t : Time} (h : t ∈ Set.Icc e.u e.v) :=
    e.window.costed_pair (Gap15.affordable room) repair site (e.window.opening_of_capture first) eq shield h
  refine patch_fast (i:=k) (site.space.smaller (by decide))
    (shield.sub (by decide) (le_self_add.trans eq.le) le_rfl)
    (site.young first.2.1.now.1 first.2.1.now.2) ?_ (e.forced_late site safe ?_)
  · intro t h b
    have q := paid h b
    exact ⟨q.1.plain,q.2.1⟩
  intro t h b
  exact paid h b

end Closed

end Stage

end
end Gacs.Paper.Frontier
