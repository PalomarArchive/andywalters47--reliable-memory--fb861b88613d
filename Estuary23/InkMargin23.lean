module

public import Tide23.Locate
public import Survey23.Pin
public import Harbor23.ExitRoot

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

def HomeMargin (j : Stage p e) (o : ℤ) (u b : Time) (D dye : Bool) :=
  ∃ t ∈ Set.Icc u b, ∃ y, Gap15.belonging j.A o y t ∧
    (j.s.process+4*j.s.Q) < (j.data y t).core.val.age.val ∧
    (j.data y t).core.val.growing D = true ∧ (j.data y t).core.val.color = dye

theorem landedMargin (tag : badge D dye (headAt j.r j.h ⟨x,v⟩))
    (member : (headAt j.r j.h ⟨x,v⟩).kind = .member)
    (paid : j.priorCell o l ⟨x,v⟩) (window : v ∈ Set.Icc u b)
    (price : l+((j.s.process+4*j.s.Q:ℕ):Time)*(j.s.low/4) ≤ u) :
    HomeMargin j o u b D dye := by
  refine ⟨v,window,x,⟨?_,member⟩,?_,?_,tag.1⟩
  · change x-(headAt j.r j.h ⟨x,v⟩).addr.val*j.s.B = o
    exact sub_eq_iff_eq_add.mpr paid.1.2.2
  · by_contra! bad
    have q : age j.r j.h ⟨x,v⟩ 0 ≤ (j.s.process+4*j.s.Q) := by unfold age; rw [zero_mul,add_zero];exact bad
    have lag := paid.2.2
    have pos : 0 < j.s.low/4 := div_pos (limits j.s).2.2.1 (by norm_num)
    exact (lt_add_of_pos_right v pos).not_ge (lag.trans
      ((add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr q) zero_le) _).trans
       (price.trans window.1)))
  · exact (tag.2.resolve_left (fun g => by simp [member] at g)).2

theorem descendMargin (tie : Tie j) (f : Gap15.funded j.s) (dry : j.clearBand o a b)
    (early : a+4*j.s.high ≤ u)
    (paid : j.priorCell o l ⟨x,v⟩) (tag : badge D dye (headAt j.r j.h ⟨x,v⟩))
    (span : radius j.r j.h ⟨x,v⟩ < k)
    (cap : (headAt j.r j.h ⟨x,v⟩).age.val+k ≤ Gap15.stopAt j.s)
    (price : l+(k:Time)*j.s.high+((j.s.process+4*j.s.Q:ℕ):Time)*(j.s.low/4) ≤ u)
    (room : u+(k:Time)*(267*j.s.high) ≤ v) (hi : v ≤ b) :
    HomeMargin j o u b D dye := by
  induction k generalizing x v l with
  | zero => omega
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at room
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc,add_right_comm l] at price
    have start : l+j.s.high ≤ u := le_self_add.trans (le_self_add.trans price)
    by_cases m : (headAt j.r j.h ⟨x,v⟩).kind = .member
    · exact landedMargin tag m paid ⟨le_self_add.trans (le_self_add.trans room),hi⟩
        ((add_le_add_left (le_self_add.trans le_self_add) _).trans price)
    obtain ⟨t,⟨lo,up⟩,y,h,rad,ageT,mark⟩ := step tie f dry (early.trans le_self_add)
      ⟨⟨paid.1,m,le_rfl⟩,paid,tag⟩ (by omega) hi (start.trans le_self_add) room
    exact ih h mark (by omega) (by omega) price lo (up.trans hi)

theorem toMargin (tie : Tie j) (f : Gap15.funded j.s) (dry : j.clearBand o a b)
    (start : l ≤ a) (long : WingLine.due j (u+534*halfRead j.s) < v) (hi : v ≤ b)
    (tag : badge D dye (headAt j.r j.h ⟨x,v⟩))
    (paid : j.priorCell o l ⟨x,v⟩) (early : a+4*j.s.high ≤ u)
    (price : l+2*halfRead j.s+((j.s.process+4*j.s.Q:ℕ):Time)*(j.s.low/4) ≤ u) :
    HomeMargin j o u b D dye := by
  have au : a ≤ u+534*halfRead j.s := (le_self_add.trans early).trans le_self_add
  obtain ⟨z,t,lo,up,h,mark,m⟩ := forced tie
    (show j.clearBand o (u+534*halfRead j.s) b from
      fun y h v l r => dry y h v (au.trans_lt l) r) (start.trans au) long hi tag paid
  rcases m with mem|cap
  · exact landedMargin mark mem h ⟨le_self_add.trans lo,up⟩
      ((add_le_add_left le_self_add _).trans price)
  refine descendMargin tie f dry early h mark (j.inside_radius h.1) cap ?_ ?_ up
  · convert price using 1; unfold halfRead; push_cast;ring
  · convert lo using 1; unfold halfRead; push_cast;ring

end
end Gacs.Paper.Frontier.Stage.PaidWing

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15 Seventeen.Locus
open Stage WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}
  {a c t : Time} {o y : ℤ} {k i : ℕ} {d : Bool}

open Stage.WingLine
variable {x : ℤ} {u w : Time} {hue : Bool}

theorem highMargin {s : Level} {r v : Time} {k : ℕ}
    (room : Lift21.wideEnough ≤ s.plan.R)
    (old : s.next.high ≤ v) (near : v ≤ w+10000000*halfRead s)
    (when₀ : r+267*s.high=w) (age₀ : s.U-1 ≤ k+(15000000*s.Q+801)) :
    ∃ l, priorPhase s l r k ∧
      l+2*halfRead s+((s.process+4*s.Q:ℕ):Time)*(s.low/4)+3000000000000*halfRead s ≤ w ∧
      l+4000000000000*halfRead s ≤ w := by
  let n := (s.process+4*s.Q)+100000000000000*s.Q
  have cap := vastEnd s room
  have q := (stages s).1
  have bound : n+1 ≤ k := by unfold n;omega
  have positive := (limits s).2.2.1
  have h := (limits s).2.2.2.1
  have lim := (limits s).2.2.2.2
  have tick : s.high ≤ halfRead s :=
    le_mul_of_one_le_left zero_le (by exact_mod_cast (show 1 ≤ s.Q by omega))
  have span : 200000000000000*halfRead s ≤ (s.U:Time)*s.high := by
    unfold halfRead;rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 200000000000000*s.Q ≤ s.U by omega)) zero_le
  have fit : (n:Time) * (s.low/4) ≤ r := by
    have upper := (clock_floor s).trans old
    have small : (n:Time)*(s.low/4) ≤ (s.U:Time)*s.high := by
      exact mul_le_mul (by exact_mod_cast (show n ≤ s.U by unfold n;omega))
        ((div_le_self zero_le (by norm_num)).trans h) zero_le zero_le
    rify at upper near when₀ small span tick positive h ⊢
    linarith only [upper,near,when₀,small,span,tick,positive,h]
  obtain ⟨l,eq⟩ := exists_add_of_le fit
  rw [add_comm] at eq
  refine ⟨l,?_,?_⟩
  · unfold priorPhase
    rw [eq,add_assoc,←one_mul (s.low/4)] -- use n+1 paid calls
    convert add_le_add_right (mul_le_mul_of_nonneg_right
      (show ((n+1:ℕ):Time) ≤ (k:Time) by exact_mod_cast bound)
      (show 0 ≤ s.low/4 from zero_le)) l using 1
    all_goals push_cast;ring
  have price : l+((s.process+4*s.Q:ℕ):Time)*(s.low/4)+5000000000000*halfRead s ≤ w := by
    have mul := mul_le_mul_of_nonneg_left lim (show (0:Time) ≤ s.Q from zero_le)
    unfold n at eq
    push_cast at eq
    unfold halfRead
    have pr : (0:Time) ≤ s.Q*s.high := zero_le
    rify at eq mul when₀ positive h pr ⊢
    linarith only [eq,mul,when₀,positive,h,pr]
  constructor
  · rify at price ⊢;linarith only [price,NNReal.coe_nonneg (halfRead s)]
  have gap : 0 ≤ ((s.process+4*s.Q:ℕ):Time)*(s.low/4) := zero_le
  rify at price gap ⊢;linarith only [price,gap,NNReal.coe_nonneg (halfRead s)]

end
end Gacs.Paper.Frontier.Cradle.Glass
