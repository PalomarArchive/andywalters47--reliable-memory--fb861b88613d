module

public import Gacs.Paper.S17.LaneDuration

/-! §16.4 → §20.2. Choose one column using the entire direct guard, including all lookbacks paid by the repaired endpoint. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

namespace Stage.Closed
variable {p : Design} {d : ℝ} {j : Stage p d} (e : j.Closed) {side : Bool}

/-- The charged upper work period covers the §19.5 lookback
and the four backward lower periods of the §10.16 tests. -/
theorem look_margin (s : Level) :
    (Nineteen.lookback s:Time)+4*s.high ≤ s.next.high := by
  let R := s.plan.R
  let n := s.n
  have h : 2*Q R n+4 ≤ hiFactor R n := by
    have size : 210 ≤ Q R n := (stages s).1
    have r : 3 ≤ R := le_trans (by decide) s.plan.large
    have t := Nat.mul_le_mul_right (Q R n) r
    exact le_trans (show 2*Q R n+4 ≤ R*Q R n by omega)
      ((Nat.le_mul_of_pos_right _ (by omega : 0 < P R n+1)).trans (Nat.le_add_right _ _))
  have t := Nat.mul_le_mul_right (upper R n) h
  rw [Nat.add_mul,mul_comm (hiFactor R n)] at t
  change (↑(2*Q R n*upper R n):Time)+4*(↑(upper R n):Time) ≤ ↑(upper R (n+1))
  rw [Eleven.upper]
  exact_mod_cast t

/-- This choice ensures all earlier reads on the lane are
undamaged as well. Occupancy remains a separate question. -/
def shield (side : Bool) :=
  ∀ z, e.strip side z → ∀ t, Ten.active j.s.next.high e.a t → j.h z t ∉ j.M.L.bad

theorem protected_column : ∃ side, e.shield side := by
  by_cases g : e.shield false
  · exact ⟨false,g⟩
  unfold shield at g
  push Not at g
  obtain ⟨z,zi,t,tl,bt⟩ := g
  refine ⟨true,?_⟩
  intro w wi r rl br
  have near := (e.local_damage (e.inside zi) (e.inside wi) tl rl bt br).2
  have b : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  simp only [strip,lane,Bool.false_eq_true,ite_false,ite_true] at zi wi
  linarith only [near,zi,wi,b]

theorem original_free (s : e.shield side) : e.free side :=
  fun z hz t l => s z hz t (e.active l.1 l.2)

/-- Every point in the reported lookback now enjoys the
entire real backward guard, even at its first possible date. -/
theorem past_on (recent : e.a < e.u+j.s.next.high)
    (reach : e.u < b+Nineteen.lookback j.s) (before : b < t+4*j.M.P.upper)
    (limit : t ≤ e.v) : Ten.active j.s.next.high e.a t := by
  refine ⟨?_,limit.trans e.watched.2.2.2.1.2⟩
  have a : e.u < t+j.s.next.high := by
    apply reach.trans_le
    have h := (add_le_add_left before.le (Nineteen.lookback j.s:Time))
    rw [add_assoc,add_comm (4*j.M.P.upper)] at h
    exact h.trans (add_le_add_right (look_margin j.s) _)
  rw [two_mul,← add_assoc]
  exact recent.trans (add_lt_add_left a _)

theorem open_read (recent : e.a < e.u+j.s.next.high)
    (g : e.shield side) (lo : e.lane side-63*j.s.B ≤ x) (hi : x ≤ e.lane side+63*j.s.B)
    (reach : e.u < t+Nineteen.lookback j.s) (last : t+3*j.M.P.upper ≤ e.v) :
    Fourteen.guard j.M j.h x t true := by
  apply Fourteen.cover
  rintro w early late ⟨z,hz,hurt⟩
  have pos := Ten.in_I.mp hz
  change 10*x-31*j.s.B ≤ 10*z ∧ 10*z < 10*x+41*j.s.B at pos
  have band : e.strip side z := by unfold strip; omega
  exact g z band w (e.past_on recent reach early (late.trans last)) hurt

end Stage.Closed

end
end Gacs.Paper.Frontier
