module

public import Gacs.Paper.S17.ReserveIncident

/-! §17.2(1). Locate the possible failed physical calls in one block of at most Δ tested pitches. -/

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

/-- Outside this scar the test is genuine through the entire interval,
including the two pre-capture observations. -/
theorem outside_scar (on : k < j.s.Q) (back : e.u ≤ t+2*j.s.high) (stop : t ≤ e.v)
    (ok : ¬e.scar k) :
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
  apply ok
  refine ⟨z,w,?_,side⟩
  refine ⟨test_band on (y:=Nineteen.place j.s e.y k) (by simp) close,?_,hit⟩
  refine ⟨e.early w ?_,high.trans ((add_le_add_left stop _).trans e.stop)⟩
  exact back.trans_lt ((add_lt_add_left low (2*j.s.high)).trans_eq (by ring))


/-- The width bound includes both test margins, not only the
directly marked positions. Off-lattice lower marks are allowed. -/
theorem scar_span {l : ℕ} (left : e.scar k) (right : e.scar l) :
    l < k+delta := by
  obtain ⟨y,u,h,L⟩ := left
  obtain ⟨z,w,g,R⟩ := right
  have short : |y-z| < 4*(j.s.next.B:ℤ) := by
    have a := Ten.in_I.mp h.1
    have b := Ten.in_I.mp g.1
    simp only [Bool.false_eq_true,ite_false] at a b
    rw [abs_lt]
    omega
  have close := (grouped j.r j.h e.guarded h g short).1
  change |y-z| < 12*(j.s.B:ℤ) at close
  have B : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  by_contra! gap
  have far : (k:ℤ)*j.s.B+21*j.s.B ≤ (l:ℤ)*j.s.B := by
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (by unfold delta at gap; exact_mod_cast gap) B.le
  rw [abs_lt] at close
  simp only [Ten.in_I,ite_true,Nineteen.place] at L R
  omega

end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
