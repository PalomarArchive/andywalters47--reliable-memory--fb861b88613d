module

public import Gacs.Paper.Frontier.ReachYoung

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace Reach
open Stage
variable {p : Design} {d : ℝ} {j : Stage p d} {x y z : ℤ} {b t : Time}

theorem service (init : j.startBirth) (g : screened j x t)
    (fresh : Control.firstRead (j.data x b)) (u : t ≤ b+29*j.M.P.upper) :
    IntervalChecks j.M j.h x b t := by
  refine ⟨j.ok.2,j.ground.regular.right,j.ground.regular.finite,?_,
    fun v _ vt => here g v vt⟩
  intro v bv vt
  obtain ⟨_,_,o,_⟩ := reserve init
    (fun _ near _ rv => g _ near _ (rv.trans vt)) fresh bv (vt.trans u)
  apply (p.present j.n _).mpr
  rcases o with ⟨_,e⟩|⟨r,_⟩
  · change (j.data x v).kind ≠ .vac
    rw [e.1]; decide
  exact r.1.1

/-- The open-side clock of an actual first occupant is visible by call 17. -/
theorem face {i : Bool} (init : j.startBirth) (g : screened j x t)
    (fresh : Control.firstRead (j.data x b)) (sw : switch j.h x b)
    (u : t ≤ b+29*j.M.P.upper) (k : b+17*j.M.P.upper ≤ t)
    (ready : cooldown j.issuer (j.h x b) i = creatingDelay)
    (free : ∀ v, b ≤ v → v ≤ t → ¬∃ y, Ten.neighbor j.M.L j.M.B (atTime j.h v) x i y) :
    j.calling x i t := by
  have run := service init g fresh u
  refine ⟨?_,short_call j.issuer i run sw ready free k⟩
  have due : b+j.M.P.upper ≤ t :=
    (show b+j.M.P.upper ≤ b+17*j.M.P.upper from by
      rw [←NNReal.coe_le_coe]; push_cast; linarith [NNReal.coe_nonneg j.M.P.upper]).trans k
  obtain ⟨_,_,o,z⟩ := reserve init g fresh (le_self_add.trans due) u
  rcases o with ⟨e,_⟩|⟨r,_⟩
  · obtain ⟨v,bv,vt,s,_⟩ := next_read run sw le_rfl due
    exact (z e _ bv (vt.trans due) s).elim
  exact j.ground.letters _ r.1

theorem loaded (init : j.startBirth) (quick : j.startQuick)
    (clean : Fourteen.guard j.M j.h x b true) (born : Ten.birth j.M.L j.h x b) :
    Control.firstRead (j.data x b) ∧ ∀ i, cooldown j.issuer (j.h x b) i = creatingDelay := by
  rcases le_or_gt b j.M.P.upper with h|h
  · exact ⟨init x b h clean born,quick x b h clean born⟩
  have test := late_valid h clean born
  refine ⟨initialized test born,?_⟩
  obtain ⟨u,e,q⟩ := test
  obtain ⟨v,d,o⟩ := born.2
  exact (j.fills.start u _ (by rwa [left_unique e d]) born.1 q).2.2

end Reach

end
end Gacs.Paper.Frontier
