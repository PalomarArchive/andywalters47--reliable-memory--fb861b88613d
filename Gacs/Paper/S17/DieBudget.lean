module

public import Gacs.Paper.S17.MarkTrace

/-! §17.2 → 14.3. Even an active, continuously paid Die call cannot outrun the Watch-depth wave from an unannounced start. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}
namespace Stage
variable (j : Stage p d) {x : ℤ} {r : Bool} {n : ℕ} {a u b t : Time}

abbrev dieLeft (x : ℤ) (a : Time) := Fourteen.left (j.cell (j.A.h x a)).2.death

/-- Every surviving update loses at most one Die call,
including the reset of a corrupted zero timer. -/
theorem spend_death {s : Level} {i : Ten.Input (Control.S s)} {w : Control.D s}
    (f : Control.Follows i w) (y : i.center.2.kind.live) (z : w.kind.live) :
    Fourteen.left i.center.2.death ≤ Fourteen.left w.death + 1 := by
  have step := (f.survivor y z).1
  rw [Control.timerOut] at step
  split at step
  · exact (Fourteen.drops _ (by decide : 0 < p₁) step).le
  rw [← Option.some.inj step]
  exact (Fourteen.range _ (by decide : 0 < p₁)).2

/-- Fewer than 42 upper periods permit at most 64 changes
in the measured interval, including both partial dwells. -/
theorem depth_credit (r : MemberRun j.A x a b) (short : b < a+42*j.M.P.upper) :
    j.dieLeft x a ≤ j.dieLeft x b + 64 := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x r.first
  have low : 42*j.M.P.upper ≤ (↑(63:ℕ):Time)*j.M.P.lower := by
    have ratio : 2*j.M.P.upper ≤ 3*j.M.P.lower := (limits j.s).2.2.2.2
    simp only [← NNReal.coe_le_coe,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_natCast] at ratio ⊢
    norm_num
    linarith
  have cap : g.n ≤ 64 := by
    by_contra! long
    have k : 63+1 < g.n := long
    exact short.not_ge ((add_le_add_right low a).trans
      ((interior_toll g r 63 k).trans (g.point k.le).2.1))
  exact (j.spent_run r g (fun w => Fourteen.left w.death) spend_death).trans
    (Nat.add_le_add_left cap _)

/-- No unannounced member has a short timer, whatever
the exact residual counter or zero-reload state. -/
theorem no_announcement (e : (j.cell (j.A.h x a)).2.death.dying = false) :
    65 < j.dieLeft x a := by
  simp only [dieLeft,Fourteen.left,e,Bool.false_eq_true,ite_false,p₁,p₀]
  omega

end Stage
end
end Gacs.Paper.Frontier
