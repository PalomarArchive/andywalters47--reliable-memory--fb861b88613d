module

public import Gacs.Paper.Frontier.CradleBoundary
public import Gacs.Paper.Time19.PressureBoundEnds
public import Gacs.Paper.Frontier.CorridorGoal

@[expose] public section

-- kept: only what the growth proof uses
/-! §21.4. The actual physical turnover and colour hypotheses follow from the one start supplied at this very level. -/
namespace Gacs.Paper.Frontier.Cradle.Corridor
open MeasureTheory Eleven Twelve Thirteen Fourteen SelfOrg Lift21
open Time19 Time19.Chase Time19.Chase.Pressure 
open scoped Control Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
variable {p : Design} {δ : ℝ} {r : Stage p δ} {x y z l h : ℤ} {t u : Time}
variable {g : Goal} {e : Round g}

theorem cover : Coverage := by
  intro p δ j init
  constructor
  · exact Stage.supply (j := j)
      (fun _ c => c.keeps (c.pending init) (c.paid_birth init) c.source_guard)
      (fun _ c t =>
        c.first_of_launch (c.after_two init) (c.after_early init) (c.keeps (c.pending init) (c.paid_birth init) c.source_guard)
          t (c.launches (c.pending init) (c.paid_birth init) c.source_guard (c.after_early init) t))
      (fun _ c t =>
        c.second_of_launch (c.after_two init) (c.after_early init) (c.keeps (c.pending init) (c.paid_birth init) c.source_guard)
          t (c.launches (c.pending init) (c.paid_birth init) c.source_guard (c.after_early init) t)
          (c.repeats (c.pending init) (c.paid_birth init) c.source_guard t))
  exact Stage.travel (j := j) fun w => w.ancestry

theorem width (r : Stage p δ) :
    room r + 3*(r.s.B:ℤ) ≤ 3*big p.plan r.n := by
  change (2*(r.s.Q:ℤ)+7)*r.s.B + 3*(r.s.B:ℤ) ≤ 3*(r.s.next.B:ℤ)
  have wide : 23*(r.s.B:ℤ) ≤ (r.s.next.B:ℤ) := by
    exact_mod_cast (Eleven.step p.plan.large r.n).bigW
  rw [(limits r.s).1,Nat.cast_mul] at wide ⊢
  rw [add_mul,mul_assoc];omega

end
end Gacs.Paper.Frontier.Cradle.Corridor

