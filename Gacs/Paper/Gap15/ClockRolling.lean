module

public import Gacs.Paper.Gap15.ClockBefore
public import Gacs.Paper.Gap15.ClockBlame

/-! G · §16.4 → §20.2. On the common early work interval every resident before the final age either uses an ordinary call or enters from an actual extension bid. This covers arbitrarily many deaths and reactivations. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time} {i : ℕ}

/-- A warm body with an early interior clock, in the original
observation band. The inherited positive-age condition is separate
from all births during the interval. -/
structure EarlyStrip (o : ℤ) (a b : Time) (i : ℕ) : Prop where
  fund : Gap15.funded j.s
  inside : 0 < i ∧ i+1 < j.s.Q
  dry : j.clearBand o a b
  safe : j.pitchGuard o a b
  warm : j.warmRow o a b
  low : ∀ u ∈ Set.Ico a b, j.belowAt o i u
  init : j.armStart o (a+2*j.s.high)

namespace EarlyStrip
variable {j : Stage p e} (r : j.EarlyStrip o a b i)

def margin (j : Stage p e) (a : Time) := a+2820*j.s.high

theorem deep (lt : margin j a < v) : ¬j.fresh a v := by
  exact (lt_of_le_of_lt (add_le_add_right
    (mul_le_mul_of_nonneg_right (show (2:Time) ≤ 2820 by norm_num) zero_le) _) lt).not_ge

theorem old {w : Time} (start : margin j a < v) (lag : v ≤ w+j.s.high) :
    a+2817*j.s.high < w := by
  apply lt_of_add_lt_add_right (show a+2817*j.s.high+j.s.high < w+j.s.high from ?_)
  rw [show a+2817*j.s.high+j.s.high = a+2818*j.s.high by ring]
  exact (lt_of_le_of_lt (add_le_add_right
    (mul_le_mul_of_nonneg_right (show (2818:Time) ≤ 2820 by norm_num) zero_le) _) start).trans_le lag

include r
theorem ordinary_or_birth (start : margin j a < v) (hi : v ≤ b)
    (now : j.beforeCut o x v) (stamp : switch j.h x w)
    (next : Seven.nextSwitch j.h x w v) :
    j.openWait x w v ∨ ((j.data x w).kind = .latent ∧
      (headAt j.r j.h ⟨x,v⟩).kind ≠ .member) := by
  obtain ⟨on,lag,edge⟩ := j.late_prior r.dry (deep start) hi now.1 next
  have salt := old start lag
  have wb := next.1.le.trans hi
  have all {t : Time} (h : t ∈ Set.Icc a b) := j.whole_until r.fund r.inside r.warm r.safe r.low h
  have present (hx : resident j.r j.h o ⟨x,w⟩) :=
    j.cold_all r.dry r.safe (fun _ h => all h) salt wb hx
  by_cases mem : (headAt j.r j.h ⟨x,v⟩).kind = .member
  · obtain ⟨n,f,rfl⟩ := j.in_pitch now.1 mem
    have h : w ∈ Set.Ico a b := ⟨le_self_add.trans edge.le,next.1.trans_le hi⟩
    have row := all ⟨h.1,h.2.le⟩
    have c := present (j.row_resident row f)
    have q := (j.body_switch r.fund r.inside r.dry r.safe r.warm r.low
      (deep start) hi now.1 mem next).2 c
    exact .inl (q.resolve_right (fun u =>
      (lt_trans (Nat.lt_succ_self _) (whole_early row r.inside f (r.low _ h))).ne u.2.2.1))
  rcases (j.arm_back r.dry (deep start) hi now.1 mem stamp next).2 with was|⟨off,_⟩
  · have pos := j.arm_positive r.dry r.init
      ((add_le_add_right (mul_le_mul_of_nonneg_right
        (show (2:Time) ≤ 2817 by norm_num) zero_le) _).trans salt.le) wb
    refine .inl (j.open_of_interior ⟨was.1.1,present was.1,?_,was.2.2.trans_lt now.2.1,
      .inl (was.2.2.trans_lt (now.2.2.resolve_right mem))⟩)
    exact pos _ was.1.1 was.1.2.1 was.1.2.2 was.2.1
  exact .inr ⟨by_contradiction fun n => off ⟨(p.present j.n _).mp on,n⟩,mem⟩

end EarlyStrip

end Stage

end
end Gacs.Paper.Frontier
