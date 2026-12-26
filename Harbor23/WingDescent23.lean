module

public import Harbor23.PaidWing
public import Gacs.Paper.Gap15.ClockDoomSite

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.PaidWing
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open WingLine
open scoped Classical ENNReal Control
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w l : Time} {n k : ℕ} {D dye : Bool}

def Home (j : Stage p e) (o : ℤ) (u b : Time) (D dye : Bool) :=
  ∃ t ∈ Set.Icc u b, ∃ y, Gap15.belonging j.A o y t ∧
    j.s.process < (j.data y t).core.val.age.val ∧
    (j.data y t).core.val.growing D = true ∧ (j.data y t).core.val.color = dye

theorem landed (tag : badge D dye (headAt j.r j.h ⟨x,v⟩))
    (member : (headAt j.r j.h ⟨x,v⟩).kind = .member)
    (paid : j.priorCell o l ⟨x,v⟩) (window : v ∈ Set.Icc u b)
    (price : l+(j.s.process:Time)*(j.s.low/4) ≤ u) :
    Home j o u b D dye := by
  refine ⟨v,window,x,⟨?_,member⟩,?_,?_,tag.1⟩
  · change x-(headAt j.r j.h ⟨x,v⟩).addr.val*j.s.B = o
    exact sub_eq_iff_eq_add.mpr paid.1.2.2
  · by_contra! bad
    have q : age j.r j.h ⟨x,v⟩ 0 ≤ j.s.process := by unfold age; rw [zero_mul,add_zero];exact bad
    have lag := paid.2.2
    have pos : 0 < j.s.low/4 := div_pos (limits j.s).2.2.1 (by norm_num)
    exact (lt_add_of_pos_right v pos).not_ge (lag.trans
      ((add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr q) zero_le) _).trans
       (price.trans window.1)))
  · exact (tag.2.resolve_left (fun g => by simp [member] at g)).2

theorem descend (tie : Tie j) (f : Gap15.funded j.s) (dry : j.clearBand o a b)
    (early : a+4*j.s.high ≤ u)
    (paid : j.priorCell o l ⟨x,v⟩) (tag : badge D dye (headAt j.r j.h ⟨x,v⟩))
    (span : radius j.r j.h ⟨x,v⟩ < k)
    (cap : (headAt j.r j.h ⟨x,v⟩).age.val+k ≤ Gap15.stopAt j.s)
    (price : l+(k:Time)*j.s.high+(j.s.process:Time)*(j.s.low/4) ≤ u)
    (room : u+(k:Time)*(267*j.s.high) ≤ v) (hi : v ≤ b) :
    Home j o u b D dye := by
  induction k generalizing x v l with
  | zero => omega
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at room
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc,add_right_comm l] at price
    have start : l+j.s.high ≤ u := le_self_add.trans (le_self_add.trans price)
    by_cases m : (headAt j.r j.h ⟨x,v⟩).kind = .member
    · exact landed tag m paid ⟨le_self_add.trans (le_self_add.trans room),hi⟩
        ((add_le_add_left (le_self_add.trans le_self_add) _).trans price)
    obtain ⟨t,⟨lo,up⟩,y,h,rad,ageT,mark⟩ := step tie f dry (early.trans le_self_add)
      ⟨⟨paid.1,m,le_rfl⟩,paid,tag⟩ (by omega) hi (start.trans le_self_add) room
    exact ih h mark (by omega) (by omega) price lo (up.trans hi)

theorem toHome (tie : Tie j) (f : Gap15.funded j.s) (dry : j.clearBand o a b)
    (start : l ≤ a) (long : WingLine.due j (u+534*halfRead j.s) < v) (hi : v ≤ b)
    (tag : badge D dye (headAt j.r j.h ⟨x,v⟩))
    (paid : j.priorCell o l ⟨x,v⟩) (early : a+4*j.s.high ≤ u)
    (price : l+2*halfRead j.s+(j.s.process:Time)*(j.s.low/4) ≤ u) :
    Home j o u b D dye := by
  have au : a ≤ u+534*halfRead j.s := (le_self_add.trans early).trans le_self_add
  obtain ⟨z,t,lo,up,h,mark,m⟩ := forced tie
    (show j.clearBand o (u+534*halfRead j.s) b from
      fun y h v l r => dry y h v (au.trans_lt l) r) (start.trans au) long hi tag paid
  rcases m with mem|cap
  · exact landed mark mem h ⟨le_self_add.trans lo,up⟩
      ((add_le_add_left le_self_add _).trans price)
  refine descend tie f dry early h mark (j.inside_radius h.1) cap ?_ ?_ up
  · convert price using 1; unfold halfRead; push_cast;ring
  · convert lo using 1; unfold halfRead; push_cast;ring

end
end Gacs.Paper.Frontier.Stage.PaidWing
