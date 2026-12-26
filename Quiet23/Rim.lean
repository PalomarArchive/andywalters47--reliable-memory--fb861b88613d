module

public import Quiet23.Pin
public import Survey23.Result

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Quiet23
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open Stage WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Damage Splice
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 430000
set_option exponentiation.threshold 6000

variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {s : Level}
    {a b c d h l p q r t u v w z : Time} {m n i k : ℕ} {e : j.New}



/-- Each test on and around a protected pitch fits the donor's direct interval. -/
theorem inside (j : MachineStage g) (on : i < j.s.Q)
    (side : 100*|y-Splice.pitch j o i| ≤ 9*(j.s.next.B:ℤ)) :
    y ∈ Ten.I j.s.next.B o false :=
  protected_pitch (s:=j.s) (x:=o) (y:=Splice.pitch j o i) on
    (by change |Splice.pitch j o i - Splice.pitch j o i| < _
        rw [sub_self,abs_zero]
        exact_mod_cast (limits j.s).2.1) side

theorem sideTest (dry : rim j o d v) (on : i < j.s.Q)
    (near : 25*|x-Splice.pitch j o i| ≤ (j.s.next.B:ℤ))
    (side : |y-x| ≤ (j.s.B:ℤ)) (old : d+7*j.s.high < u) (last : u ≤ v) :
    Fifteen.tested j.A ⟨y,u⟩ ∧ Fourteen.guard j.M j.h y u true := by
  have late : j.s.high < u := lt_of_le_of_lt
    (le_trans (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 7)) le_add_self) old
  have guards : Fourteen.guard j.M j.h y u true := by
    apply Fourteen.cover
    rintro w lo up ⟨l,loc,hurt⟩
    change u < w+4*j.s.high at lo
    change w ≤ u+3*j.s.high at up
    refine dry l (inside j on (strip_site (s:=j.s) near side loc)) w ?_
      (up.trans (add_le_add_left last _)) hurt
    have pos := positive j.s
    rify at pos old lo ⊢
    linarith only [pos,old,lo]
  exact ⟨⟨fun _ small => (late.not_ge small).elim,fun _ => guards⟩,guards⟩

/-- Pointwise tests pay for every subinterval, even when the
chosen endpoints are reversed. -/
theorem coverage (dry : rim j o d v) : Coverage (g:=g) j o (d+10*j.s.high) v := by
  have margin {u a : Time} (start : d+10*j.s.high ≤ a) (old : a < u+3*j.s.high) :
      d+7*j.s.high < u := by
    rw [show d+10*j.s.high = d+7*j.s.high+3*j.s.high by ring] at start
    exact lt_of_add_lt_add_right (start.trans_lt old)
  constructor
  · intro a b start last floor span
    refine ⟨floor,span,?_⟩
    intro i on x near
    have inspect {p : ℤ} (side : |p-x| ≤ (j.s.B:ℤ)) {t : Time} (date : t ∈ Set.Icc a b) :
        viewed j.A p t := by
      intro u before seen
      change t < u+j.s.high at seen
      have paid := seen.trans_le (add_le_add_right
        (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 3)) u)
      exact sideTest dry on near side (margin start (date.1.trans_lt paid)) (before.trans (date.2.trans last))
    have own := fun t date => inspect (p:=x) (by simp) (t:=t) date
    refine ⟨⟨j.ground,rfl,rfl,rfl,?_,?_,?_⟩,own⟩
    · exact le_self_add.trans ((two_mul _).symm.le.trans floor)
    · intro t range _
      exact own t ⟨range.1.le,range.2⟩ t le_rfl (lt_add_of_pos_right _ (positive j.s))
    intro dir t date
    apply inspect _ date
    change |Ten.shift x dir j.s.B-x| ≤ _
    cases dir <;> simp [Ten.shift,sub_eq_add_neg,add_right_comm]
  intro a b start last floor _ i on
  refine ⟨(mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 4) zero_le).trans floor,?_⟩
  intro y near u order endAt
  have small : |y-Splice.pitch j o i| ≤ (j.s.B:ℤ) := by
    rcases near with rfl|⟨dir,rfl⟩
    · change |Splice.pitch j o i - Splice.pitch j o i| ≤ _;simp
    change |Ten.shift (Splice.pitch j o i) dir j.s.B - Splice.pitch j o i| ≤ _
    cases dir <;> simp [Ten.shift]
  exact sideTest (x:=Splice.pitch j o i) dry on (by simp) small (margin start order) (endAt.trans last)
theorem guardPitch (dry : rim j o d t) (warm : d+10*j.s.high ≤ a)
    (stop : r ≤ t) : j.pitchGuard o a r := by
  intro i on u date
  have late : d+7*j.s.high < u :=
    (add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num : (7:Time) < 10)
      (Damage.positive j.s)) d).trans_le (warm.trans date.1)
  exact (sideTest dry on (x:=pitch j o i) (y:=pitch j o i) (by simp)
    (by simp) late (date.2.trans stop)).2

theorem reserveHere (clear : rim j o d v) (ready : d+56000001*j.s.high ≤ t)
    (endAt : t ≤ v) : Nineteen.reserve j.s j.L j.h o t := by
  rintro q early late ⟨y,loc,bad⟩
  have before := lt_of_add_lt_add_right (ready.trans_lt early)
  refine clear y loc q (before.trans_le le_self_add)
    (late.trans (add_le_add_left endAt _)) bad

/-- A member occupies an actual body pitch. No exterior resident is tested. -/
theorem atMember (dry : rim j o d t) (start : d+8*j.s.high ≤ v)
    (stop : v ≤ t) (now : resident j.r j.h o ⟨x,v⟩)
    (mem : (headAt j.r j.h ⟨x,v⟩).kind = .member) : Gap15.viewed j.A x v := by
  obtain ⟨i,on,rfl⟩ := j.in_pitch now mem
  intro r rv late
  change v < r+j.s.high at late
  have bound : d+7*j.s.high < r := by
    rw [show d+8*j.s.high=d+7*j.s.high+j.s.high by ring] at start
    exact lt_of_add_lt_add_right (start.trans_lt late)
  exact sideTest dry on (x:=pitch j o i) (by simp) (by simp [pitch]) bound (rv.trans stop)

end
end Gacs.Paper.Frontier.Cradle.Glass.Quiet23
