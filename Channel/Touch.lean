module

public import Channel.Law
public import Channel.Walk
public import Gacs.Paper.Amplifier.Persist

/-! §21.4. Every place near `c` is touched in each window of 28 periods. With `Stage.yard` this gives all facts on the
upper bodies from one zone without damage and the control at its start. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal NNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {c R x : ℤ} {E a t : Time}

/-- No damage at this level is near `c` from 34 periods before `a` to 3 periods after `E`. -/
def unhurt (j : Stage p d) (c R : ℤ) (a E : Time) :=
  ∀ y, |y-c| ≤ R → ∀ r : Time, r ≤ E+3*j.M.P.upper → a < r+34*j.M.P.upper → Ten.point y r ∉ scars p.base j.n j.w

theorem unhurt.calm (s : unhurt j c R a E) : placid j c (R-5*j.M.B) a E := by
  intro y loc v av vE
  apply Fourteen.cover
  rintro w f h ⟨z,pos,bad⟩
  have r := Ten.in_I.mp pos
  simp only [ite_true] at r
  have loc₀ := abs_le.mp loc
  apply s z (by rw [abs_le]; omega) w (h.trans (add_le_add_left vE _)) (av.trans_lt (f.trans_le
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)))
  rw [← j.ok.1.2]
  exact (Ten.damage_iff _ _ z w).mpr bad

theorem look_eq : look p.base.plan j.n = 28*j.M.P.upper := by
  unfold look
  change (↑(26:ℕ)+2:Time)*j.M.P.upper = _
  norm_num

theorem unhurt.safe (s : unhurt j c R a E) (loc : |x-c| + 9*j.M.B ≤ R) (tE : t ≤ E) :
    safe j.w j.n x a t (9*B p.base.plan.R j.n) := by
  intro y near r hi lo
  change |y-x| ≤ 9*(j.M.B:ℤ) at near
  refine s y (by have := abs_sub_le y x c; omega) r (hi.trans (add_le_add_left tE _)) ?_
  rw [look_eq (j := j)] at lo
  refine lo.trans_eq ?_
  change r+28*j.M.P.upper+6*j.M.P.upper = _
  ring

theorem touched (fill : replenish (shown p.orbit) j.w j.n) (s : unhurt j c R a E) (loc : |x-c| + 9*j.M.B ≤ R)
    (start : control (shown p.orbit) j.w j.n x a) (at' : a ≤ t) (tE : t ≤ E) :
    ∃ z r, |z-x| < (j.M.B:ℤ) ∧ r ≤ t ∧ t < r+28*j.M.P.upper ∧ j.present z r := by
  obtain ⟨_,r,⟨lo,hi⟩,z,q,near,seen⟩ := persistent j.w j.n p.orbit j.ok.1 fill at' (s.safe loc tE) start
  refine ⟨z,r,near,lo,?_,(j.display.mp seen).1⟩
  change t < r+look p.base.plan j.n at hi
  rwa [look_eq (j := j)] at hi

/-- **All facts on the upper bodies.** -/
theorem unhurt.yard (fill : replenish (shown p.orbit) j.w j.n) (s : unhurt j c (R+9*j.M.B) a E) (warm : j.M.P.upper < a)
    (start : ∀ y, |y-c| ≤ R → control (shown p.orbit) j.w j.n y a)
    (one : inked j c (R+2*j.M.B) (a+2*j.M.P.upper) E) :
    Cordon.Yard (j.M.B:ℤ) j.M.P.upper (j.M.P.lower/8) (a+2*j.M.P.upper) E c R j.present := by
  refine Stage.yard (T₀ := a) (fun y loc => s.calm y (by omega)) warm le_rfl one fun k t loc lo hi => ?_
  exact touched fill s (by omega) (start k loc) ((le_self_add.trans le_self_add).trans lo) hi

#print axioms unhurt.yard

end
end Gacs.Paper.Frontier.Stage
