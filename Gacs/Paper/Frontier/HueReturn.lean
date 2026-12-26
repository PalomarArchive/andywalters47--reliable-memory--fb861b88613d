module

public import Gacs.Paper.Frontier.HuePace
public import Gacs.Paper.Frontier.HueToll

/-! §§16.4, 21.12. An arm which may still send has a trace of its color to a member of its own body. The trace takes at most 2100Q upper dwells. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1200000
variable {p : Design} {e : ℝ} {j : Stage p e} {o x y : ℤ} {a b c t u v w m : Time} {n k : ℕ} {d : Bool}

theorem rooted.floor (R : j.rooted d o x c v) (ac : a ≤ c) : j.rooted d o x a v := by
  obtain ⟨y,q,cq,rest⟩ := R
  exact ⟨y,q,ac.trans cq,rest⟩

theorem clearBand.later (dry : j.clearBand o a b) (ac : a ≤ c) : j.clearBand o c b :=
  fun z hz t lt le => dry z hz t (ac.trans_lt lt) le

/-- An arm with an age up to the last sending age comes from its body. -/
theorem sender_rooted (up : j.s.n ≠ 0) (q3 : 3000 ≤ j.s.Q) (f : Gap15.funded j.s) (dry : j.clearBand o a b) (clean : j.cleanFor o b)
    (now : resident j.r j.h o ⟨x,v⟩) (cap : (headAt j.r j.h ⟨x,v⟩).age.val ≤ Gap15.stopAt j.s)
    (late : a+((5000*j.s.Q:ℕ):Time)*j.s.high ≤ v) (hi : v ≤ b) (ink : j.hue (j.h x v) = d) : j.rooted d o x a v := by
  obtain ⟨_,_,pos,lh,near⟩ := limits j.s
  have big := WorkBand.Cycle.Shelter.Duet.FirstInk.Spine.Passage.Chain.Seen.sizes j.s f
  have wide : 100000*j.s.Q + Gap15.shrinkAges*j.s.Q ≤ j.s.U := by
    unfold Gap15.growAt Gap15.stopAt Gap15.shrinkAges Gap15.expandAges at big
    unfold Gap15.shrinkAges
    omega
  have stop : Gap15.stopAt j.s + Gap15.shrinkAges*j.s.Q = j.s.U := Nat.sub_add_cancel (by omega)
  have posR : (0:ℝ) < j.s.low := by exact_mod_cast pos
  have lhR : (j.s.low:ℝ) ≤ j.s.high := by exact_mod_cast lh
  have nearR : 2*(j.s.high:ℝ) ≤ 3*j.s.low := by exact_mod_cast near
  have qR : (3000:ℝ) ≤ j.s.Q := by exact_mod_cast q3
  -- a young arm goes inward at once
  have quick {y : ℤ} {w : Time} (aw : a+((3000*j.s.Q:ℕ):Time)*j.s.high ≤ w) (wb : w ≤ b) (res : resident j.r j.h o ⟨y,w⟩)
      (small : (headAt j.r j.h ⟨y,w⟩).age.val+2*j.s.Q ≤ Gap15.stopAt j.s) (i : j.hue (j.h y w) = d) : j.rooted d o y a w := by
    refine rooted_young up f dry clean res le_rfl (j.inside_radius res) small (le_trans ?_ aw) wb i
    unfold depthTime paidPitch
    rw [←NNReal.coe_le_coe]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right qR (posR.le.trans lhR)]
  have av : a+((3000*j.s.Q:ℕ):Time)*j.s.high ≤ v := le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_right _ (by norm_num)) zero_le) _) late
  by_cases small : (headAt j.r j.h ⟨x,v⟩).age.val+2*j.s.Q ≤ Gap15.stopAt j.s
  · exact quick av hi now small ink
  let c : Time := v-((1000*j.s.Q:ℕ):Time)*j.s.high
  have cv : c+((1000*j.s.Q:ℕ):Time)*j.s.high = v := tsub_add_cancel_of_le (by
    refine le_trans ?_ (le_add_self.trans late)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_right _ (by norm_num)) zero_le)
  have cR := congrArg NNReal.toReal cv
  have lateR : (a:ℝ)+5000*j.s.Q*j.s.high ≤ v := by exact_mod_cast late
  push_cast at cR
  have HR : (0:ℝ) < j.s.high := posR.trans_le lhR
  have QH : (3000:ℝ)*j.s.high ≤ j.s.Q*j.s.high := mul_le_mul_of_nonneg_right qR HR.le
  have ac : a+((3000*j.s.Q:ℕ):Time)*j.s.high ≤ c := by
    rw [←NNReal.coe_le_coe]; push_cast; nlinarith
  let t : Time := c+2820*j.s.high+(((Gap15.shrinkAges*j.s.Q+2*j.s.Q)*134+2*j.s.Q*67+134:ℕ):Time)*j.s.high
  have base : opened j d o a c b t := by
    intro y w cw wm wb P i
    by_cases s : (headAt j.r j.h ⟨y,w⟩).age.val+2*j.s.Q ≤ Gap15.stopAt j.s
    · exact .inl (quick (ac.trans cw) wb P.1 s i)
    refine .inr ?_
    refine add_le_add wm (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) zero_le)
    have := cutCalls_cap (headAt j.r j.h ⟨y,w⟩) (n:=j.calls y w) (m:=133) (march_range _).2 (by norm_num)
    unfold splitReserve age
    simp only [zero_mul,add_zero]
    change (j.s.U-(headAt j.r j.h ⟨y,w⟩).age.val)*134+(2*j.s.Q-_)*67+_ ≤ _
    have h₁ : j.s.U-(headAt j.r j.h ⟨y,w⟩).age.val ≤ Gap15.shrinkAges*j.s.Q+2*j.s.Q := by omega
    have h₂ := Nat.mul_le_mul_right 134 h₁
    have h₃ := Nat.mul_le_mul_right 67 (Nat.sub_le (2*j.s.Q) (radius j.r j.h ⟨y,w⟩))
    omega
  have age₁ : 90000*j.s.Q ≤ (headAt j.r j.h ⟨x,v⟩).age.val := by omega
  have P : j.priorCell o c ⟨x,v⟩ := by
    refine ⟨now,.inl ?_,?_⟩
    · have : Gap15.stopAt j.s < j.s.U-2 := by unfold Gap15.shrinkAges at stop; omega
      exact cap.trans_lt this
    unfold priorPhase age
    simp only [zero_mul,add_zero]
    have ageR : (90000:ℝ)*j.s.Q ≤ (headAt j.r j.h ⟨x,v⟩).age.val := by exact_mod_cast age₁
    rw [←NNReal.coe_le_coe]
    push_cast
    have := mul_le_mul_of_nonneg_right ageR posR.le
    have := mul_le_mul_of_nonneg_left nearR (show (0:ℝ) ≤ j.s.Q by positivity)
    have := mul_le_mul_of_nonneg_right qR posR.le
    nlinarith
  rcases account_bound up (le_self_add.trans ac) (dry.later (le_self_add.trans ac)) clean base (le_self_add.trans cv.le) hi P ink with R|B
  · exact R
  exfalso
  have u₁ : Gap15.shrinkAges*j.s.Q ≤ j.s.U-(headAt j.r j.h ⟨x,v⟩).age.val := by omega
  generalize j.s.U-(headAt j.r j.h ⟨x,v⟩).age.val = left at u₁ B
  have uR : (Gap15.shrinkAges:ℝ)*j.s.Q ≤ left := by exact_mod_cast u₁
  have := mul_le_mul_of_nonneg_right uR HR.le
  rw [←NNReal.coe_le_coe] at B
  unfold t at B
  push_cast at B
  nlinarith
#print axioms sender_rooted
end
end Gacs.Paper.Frontier.Stage
