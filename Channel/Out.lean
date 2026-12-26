module

public import Channel.Below
public import Gacs.Paper.Frontier.WorkBandRise
public import Gacs.Paper.S17.ClockMembers

/-! §20.6 → §21.4. A small cell which sits at a place of a present upper body is one of the members of its row, and it has
the color which this pitch shows at the next reading. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

section any
variable {p : Design} {d : ℝ} {j : Stage p d} {z y x : ℤ} {t u r : Time}

/-- A member keeps its color. -/
theorem run_color (run : MemberRun j.A x u t) : (j.markAt x t).color = (j.markAt x u).color := by
  obtain ⟨p⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have bit := j.earlier_bit p run j.retained (n:=p.n) le_rfl
  rwa [p.last] at bit

theorem still.guard (dry : still j z t) (l : t ≤ r) (h : r ≤ t+(Nineteen.lookback j.s:Time))
    (size : (Nineteen.lookback j.s:Time)+3*j.s.high ≤ j.s.next.high) (y1 : z ≤ y) (y2 : y < z+(j.s.next.B:ℤ)) :
    Fourteen.guard j.M j.h y r true := by
  have B := wide_body j
  apply Fourteen.cover
  rintro w lo hi ⟨x,side,bad⟩
  have m := Ten.in_I.mp side
  simp only [ite_true] at m
  change 10*y-31*(j.s.B:ℤ) ≤ 10*x ∧ 10*x < 10*y+41*(j.s.B:ℤ) at m
  refine dry x (by omega) (by omega) w ?_ ?_ bad
  · refine l.trans (lo.le.trans (add_le_add_right ?_ _))
    have : j.s.high ≤ j.s.next.high := (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 3)).trans (le_add_self.trans size)
    exact mul_le_mul_of_nonneg_left this zero_le
  · refine hi.trans ((add_le_add_left h _).trans ?_)
    rw [add_assoc]
    exact add_le_add_right size _

end any

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z y : ℤ} {t : Time}

/-- The reading interval is short. -/
theorem short_look (j : Stage (Assembly.receiver.design g) g.val) :
    (Nineteen.lookback j.s:Time)+3*j.s.high ≤ j.s.next.high ∧ 100*(Nineteen.lookback j.s:Time) ≤ j.s.next.low := by
  obtain ⟨s₁,s₂⟩ := short_clear g j
  have lb := lookback_cast j
  have r : 2*highN j.s.next ≤ 3*lowN j.s.next := by
    have := (limits j.s.next).2.2.2.2
    rw [← low_cast,← high_cast] at this
    exact_mod_cast this
  rw [← high_cast,← high_cast,← low_cast]
  constructor
  · exact_mod_cast (by omega : Nineteen.lookback j.s+3*highN j.s ≤ highN j.s.next)
  · exact_mod_cast (by omega : 100*Nineteen.lookback j.s ≤ lowN j.s.next)

/-- **Every cell inside an upper body is a member of its row**, and its color is the one at the next reading. -/
theorem inside_row (dry : still j z t) (late : 5*j.s.next.high ≤ t) (on : lasting j z t) (here : j.present y t)
    (y1 : z ≤ y) (y2 : y < z+(j.s.next.B:ℤ)) :
    ∃ e : ℕ, t < (e:Time) ∧ (e:Time) ≤ t+(Nineteen.lookback j.s:Time) ∧ Nineteen.cohort j.r j.h z (e:Time) ∧
      ∃ i < j.s.Q, y = Nineteen.place j.s z i ∧ (j.markAt y t).color = (stateRow j.r j.h z (e:Time) i).color := by
  obtain ⟨e,te,et,row,all⟩ := below g dry late on
  have B := wide_body j
  refine ⟨e,te,et,row,((y-z)/(j.s.B:ℤ)).toNat,?_⟩
  have k0 : 0 ≤ (y-z)/(j.s.B:ℤ) := Int.ediv_nonneg (by omega) B.1.le
  have kQ : (y-z)/(j.s.B:ℤ) < j.s.Q := Int.ediv_lt_of_lt_mul B.1 (by rw [← B.2.2]; omega)
  have split := Int.emod_add_mul_ediv (y-z) (j.s.B:ℤ)
  have r0 := Int.emod_nonneg (y-z) B.1.ne'
  have r1 := Int.emod_lt_of_pos (y-z) B.1
  have cast : ((((y-z)/(j.s.B:ℤ)).toNat:ℕ):ℤ) = (y-z)/(j.s.B:ℤ) := Int.toNat_of_nonneg k0
  have eq : y = pt j z ((y-z)/(j.s.B:ℤ)) := by
    have c := all _ k0 kQ t le_rfl te.le
    have there : j.present (pt j z ((y-z)/(j.s.B:ℤ))) t := by
      have live : (j.A.F (j.A.h (pt j z ((y-z)/(j.s.B:ℤ))) t)).kind.live := by
        have m : (j.A.F (j.A.h (pt j z ((y-z)/(j.s.B:ℤ))) t)).kind = .member := c.1
        rw [m]
        trivial
      exact (j.ground.letters _ live).1
    by_contra ne
    have a₁ : pt j z ((y-z)/(j.s.B:ℤ)) < y → pt j z ((y-z)/(j.s.B:ℤ))+(j.s.B:ℤ) ≤ y := j.ground.regular.legal t _ _ there here
    have a₂ : y < pt j z ((y-z)/(j.s.B:ℤ)) → y+(j.s.B:ℤ) ≤ pt j z ((y-z)/(j.s.B:ℤ)) := j.ground.regular.legal t _ _ here there
    have e : pt j z ((y-z)/(j.s.B:ℤ)) = z+(j.s.B:ℤ)*((y-z)/(j.s.B:ℤ)) := by unfold pt; ring
    omega
  have pl : y = Nineteen.place j.s z ((y-z)/(j.s.B:ℤ)).toNat := by
    rw [Nineteen.place,cast]
    exact eq
  refine ⟨by omega,pl,?_⟩
  have run : MemberRun j.A y t (e:Time) := ⟨j.ground,te.le,fun a h => by
      have := (all _ k0 kQ a h.1 h.2).1
      rwa [← eq] at this,fun a h => dry.guard h.1 (h.2.trans et) (short_look g j).1 y1 y2⟩
  have same := run_color run
  rw [← same]
  conv_lhs => rw [pl]
  rfl

#print axioms inside_row

end
end Gacs.Paper.SteadyBirth
