module

public import Gacs.Paper.S17.RecoveryWindow

/-! §20.2. Pay the entire spatial and temporal footprint of a restricted member call. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace RecoveryWindow
variable (e : j.RecoveryWindow)

/-- A failed lower test at an addressed cell must exhibit a real
direct hit in the charged five-period watch. Include both preceding
settling dwells, the four-dwell lookback and the forward three. -/
theorem pitch_test (on : k < j.s.Q) (back : e.u ≤ t+2*j.s.high) (stop : t ≤ e.v)
    (ok : ∀ z w, hitAt j.s j.L j.h e.y e.a false z w →
      |z-Nineteen.place j.s e.y k| ≤ 5*(j.s.B:ℤ) →
      t < w+4*j.s.high → w ≤ t+3*j.s.high → False) :
    guard j.M j.h (Nineteen.place j.s e.y k) t true := by
  apply Fourteen.cover
  rintro w low high ⟨z,side,hit⟩
  change t < w+4*j.s.high at low
  change w ≤ t+3*j.s.high at high
  have close : |z-Nineteen.place j.s e.y k| ≤ 5*(j.s.B:ℤ) := by
    rw [Ten.in_I] at side
    simp only [ite_true,show j.M.B=j.s.B from rfl] at side
    rw [abs_eq_max_neg]
    omega
  apply ok z w _ close low high
  refine ⟨test_band on (y:=Nineteen.place j.s e.y k) (by simp) close,?_,hit⟩
  refine ⟨e.early w ?_,high.trans ((add_le_add_left stop _).trans e.stop)⟩
  exact back.trans_lt ((add_lt_add_left low (2*j.s.high)).trans_eq (by ring))

/-- A clear interval of dates suffices for a whole colony,
without assuming clearance before or after the actual tests. -/
theorem watch_clear (start : e.u ≤ a+2*j.s.high) (stop : b ≤ e.v)
    (none : ∀ w, a < w+4*j.s.high → w ≤ b+3*j.s.high →
      ¬smudge j.s j.L j.h e.y e.a w) : j.pitchGuard e.y a b :=
  fun _ on _ date => e.pitch_test on (start.trans (add_le_add_left date.1 _))
    (date.2.trans stop) (fun z w hit _ l u =>
      none w (date.1.trans_lt l) (u.trans (add_le_add_left date.2 _)) ⟨z,hit⟩)

end RecoveryWindow

end Stage

end
end Gacs.Paper.Frontier
