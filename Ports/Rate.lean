module

public import Suffix23

/-! CLAUDE_1, 24 December 2026. §§16.4, 17.2. How fast the ages of a clean whole row rise, in both directions, with
the constant 132 of a single age: at least one age every 132 upper dwells, at most one every 132 lower dwells. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w : Time} {i k n : ℕ}
set_option maxHeartbeats 1600000

/-- **Not slower.** -/
theorem BodyStrip.risen (body : j.BodyStrip o a b i)
    (on : n < j.s.Q) (late : EarlyStrip.margin j a ≤ w)
    (young : (stateRow j.r j.h o w n).age.val ≤ Gap15.stopAt j.s)
    (room : w+2000*(j.s.Q:Time)*j.s.high ≤ t) (last : t ≤ b) :
    t+((132*(j.s.U-(stateRow j.r j.h o t n).age.val):ℕ):Time)*j.s.high ≤
      w+1900*(j.s.Q:Time)*j.s.high+((132*(j.s.U-(stateRow j.r j.h o w n).age.val):ℕ):Time)*j.s.high := by
  have H : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have atT : depthTime j.s w (2*j.s.Q)+2*j.s.high ≤ t :=
    (add_le_add_right (mul_le_mul_of_nonneg_right
      (show (2:Time) ≤ 2820 by norm_num) zero_le) _).trans
      ((deepPrice j.s w).trans ((add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by norm_num : (1360:Time) ≤ 2000) zero_le) zero_le) _).trans room))
  have aw : a+j.s.high ≤ w := (add_le_add_right (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1:Time) ≤ 2820 by norm_num) (zero_le (a:=j.s.high))) a).trans late
  have before := body.full_cut on (aw.trans (le_self_add.trans room)) last
  have band := body.stable late (atT.trans last)
  have price := band.paid (body.prefixPrice on late young) (le_self_add.trans atT) last before
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) zero_le) _)
    (price.trans (le_of_eq (by rw [mul_comm 132])))
  change _ ≤ (j.s.U-((headAt j.r j.h ⟨Nineteen.place j.s o n,t⟩).age.val+0*j.s.U))*132+_+0
  rw [zero_mul,add_zero]
  change 132*(j.s.U-(headAt j.r j.h ⟨Nineteen.place j.s o n,t⟩).age.val) ≤ _
  omega

theorem SpanRear.toCut {l h : Time} (r : SpanRear j o a b i n w k l h) :
    h ≤ l+4600*(j.s.Q:Time)*j.s.high+((132*(j.s.U-(stateRow j.r j.h o w n).age.val):ℕ):Time)*j.s.high := by
  by_contra! room
  have H : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have Q : (0:Time) < j.s.Q := Nat.cast_pos.mpr (by have := (stages j.s).1; omega)
  let D := ((132*(j.s.U-(stateRow j.r j.h o w n).age.val):ℕ):Time)*j.s.high
  let u := l+4500*(j.s.Q:Time)*j.s.high+D
  have ut : u < h := lt_of_le_of_lt (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (4500:Time) ≤ 4600) zero_le) zero_le) _) le_rfl) room
  have lu : l ≤ u := le_self_add.trans le_self_add
  have wu : w ≤ u := le_self_add.trans (r.lag.trans lu)
  have au : a ≤ u := le_self_add.trans (r.late.trans wu)
  have ub := ut.trans_le r.last
  have atU : depthTime j.s l (2*j.s.Q)+2*j.s.high ≤ u :=
    (add_le_add_right (mul_le_mul_of_nonneg_right
      (show (2:Time) ≤ 2820 by norm_num) zero_le) _).trans
      ((deepPrice j.s l).trans ((add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by norm_num : (1360:Time) ≤ 4500) zero_le) zero_le) _).trans le_self_add))
  have row := r.body.rows u ⟨au,ub.le⟩
  have before : j.beforeCut o (Nineteen.place j.s o n) u :=
    ⟨j.row_resident row r.pitch,lt_trans (Nat.lt_succ_self _)
      (whole_early row r.body.inside r.pitch (r.body.low _ ⟨au,ub⟩)),.inr (row.2.2 _ r.pitch).2⟩
  have band := r.stable (atU.trans ut.le)
  have price := band.paidKept r.marches (kept_body r.pitch) r.prefixKept
    (le_self_add.trans atU) ut.le before
  have contradiction : u ≤ l+2360*(j.s.Q:Time)*j.s.high+D := le_self_add.trans (price.trans (le_of_eq (by
    unfold D; rw [mul_comm 132])))
  have small : l+2360*(j.s.Q:Time)*j.s.high+D < u := by
    unfold u
    exact add_lt_add_of_lt_of_le (add_lt_add_right (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (by norm_num) Q) H) _) le_rfl
  exact small.not_ge contradiction

/-- **The end of the period comes in time**, from any age. -/
theorem BodyStrip.ends (body : j.BodyStrip o a b i)
    (on : n < j.s.Q) (late : EarlyStrip.margin j a ≤ w) (old : 4*j.s.Q ≤ (stateRow j.r j.h o w n).age.val) :
    b ≤ w+20000*(j.s.Q:Time)*j.s.high+
      4*(((132*(j.s.U-(stateRow j.r j.h o w n).age.val):ℕ):Time)*j.s.high) := by
  by_contra! exceeds
  let k := (stateRow j.r j.h o w n).age.val-4*j.s.Q
  have q := (stages j.s).1
  have rear : j.Rear o a b i n w k := by
    have bound : (stateRow j.r j.h o w n).age.val < j.s.U :=
      (stateRow j.r j.h o w n).age.isLt
    refine ⟨body,on,late,?_,?_⟩ <;> unfold k <;> omega
  let D := 5000*(j.s.Q:Time)*j.s.high+((132*(j.s.U-(stateRow j.r j.h o w n).age.val):ℕ):Time)*j.s.high
  have H : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have Q : (0:Time) < j.s.Q := Nat.cast_pos.mpr (by omega)
  have large : j.s.high ≤ D := by
    have min : (1:Time) ≤ 5000*(j.s.Q:Time) := by
      exact_mod_cast (show 1 ≤ 5000*j.s.Q by omega)
    refine le_trans ?_ le_self_add
    simpa only [one_mul] using mul_le_mul_of_nonneg_right min (zero_le : (0:Time) ≤ j.s.high)
  have finish : w+D+D+D+D ≤ b := by
    refine le_trans ?_ exceeds.le
    exact le_of_eq (by unfold D;ring)
  have less (l : Time) : l+4600*(j.s.Q:Time)*j.s.high+
      ((132*(j.s.U-(stateRow j.r j.h o w n).age.val):ℕ):Time)*j.s.high < l+D := by
    unfold D
    rw [add_assoc]
    exact add_lt_add_right (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (by norm_num) Q) H) le_rfl) _
  rcases rear.choose (add_le_add_right large w) le_self_add le_self_add le_self_add
      finish with r|r|r <;> exact (r.toCut).not_gt (less _)

/-- **Not faster.** -/
theorem BodyStrip.climbs (body : j.BodyStrip o a b i) (on : n < j.s.Q) (late : EarlyStrip.margin j a ≤ w)
    (wt : w ≤ t) (tb : t ≤ b) :
    ∃ K : ℕ, 132*(stateRow j.r j.h o t n).age.val ≤ 132*(stateRow j.r j.h o w n).age.val+400+K ∧
      w+(K:Time)*j.s.low ≤ t := by
  have H : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  obtain ⟨v,vt,sw,same,_⟩ := latest j.ground.regular.right j.ground.regular.finite (Nineteen.place j.s o n) t
  rcases le_or_gt v w with vw|wv
  · refine ⟨0,?_,by rwa [Nat.cast_zero,zero_mul,add_zero]⟩
    have eq : j.h (Nineteen.place j.s o n) w = j.h (Nineteen.place j.s o n) t := by
      by_contra ne
      obtain ⟨c,wc,ct,cs,_⟩ := firstExit (P:=fun s => s = j.h (Nineteen.place j.s o n) w)
        (x:=Nineteen.place j.s o n) j.ground.regular.right j.ground.regular.finite wt rfl (fun h => ne h.symm)
      have := (‹∀ t', t' ≤ t → switch j.h _ t' → t' ≤ v› c ct cs)
      exact (wc.trans_le this).not_ge vw
    have eq' : stateRow j.r j.h o w n = stateRow j.r j.h o t n := congrArg j.r.state eq
    rw [eq']
    omega
  have aw : a+2817*j.s.high < w := lt_of_lt_of_le (add_lt_add_right
    (mul_lt_mul_of_pos_right (by norm_num) H) _) late
  have run : MemberRun j.A (Nineteen.place j.s o n) w v := by
    refine ⟨j.ground,wv.le,fun z h => ((body.rows z ⟨le_self_add.trans (aw.le.trans h.1),h.2.trans (vt.trans tb)⟩).2.2 n on).2,
      fun z h => body.safe n on z ⟨le_self_add.trans (aw.le.trans h.1),h.2.trans (vt.trans tb)⟩⟩
  have free : ∀ z ∈ Set.Ico w v, (j.A.F (j.h (Nineteen.place j.s o n) z)).frozen.val = 0 := by
    intro z h
    exact j.thawed_rim (j.outer_rim body.dry) body.safe (fun t d => (body.rows t d).cohort) (aw.trans_le h.1)
      (h.2.le.trans (vt.trans tb)) (j.rim_self on)
      (j.row_resident (body.rows z ⟨le_self_add.trans (aw.le.trans h.1),h.2.le.trans (vt.trans tb)⟩) on)
  obtain ⟨ps,q⟩ := Stage.to_switch run free sw
  obtain ⟨zero,amount⟩ := Stage.Tick.total q
  change ((j.A.F (j.h (Nineteen.place j.s o n) v)).age.val:ℤ)-(j.A.F (j.h (Nineteen.place j.s o n) w)).age.val ≤ _ at amount
  have d := Fifteen.partial_cost j.A j.c.wait q
  rw [zero] at d
  refine ⟨ps.length-(delta+1),?_,?_⟩
  · have eq : (stateRow j.r j.h o t n).age.val = (j.A.F (j.h (Nineteen.place j.s o n) v)).age.val := by
      exact congrArg (fun s => (j.r.state s).age.val) same
    have eq' : (stateRow j.r j.h o w n).age.val = (j.A.F (j.h (Nineteen.place j.s o n) w)).age.val := rfl
    rw [eq,eq']
    norm_num [p₁,p₀,delta] at d ⊢
    omega
  have cost : TraceBudget j.A ⟨_,w⟩ ps ⟨_,v⟩ :=
    ⟨Fifteen.weaken q (fun _ _ k => .inl (.inl k.upright)),(Stage.Tick.count q).1.trans (by omega)⟩
  have elapsed := Fifteen.full_time _ cost (Fifteen.weaken q (fun _ _ k => k.dwell))
    (Fifteen.weaken q (fun _ _ k => k.no_transfer))
  exact elapsed.trans vt

end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.BodyStrip.risen
#print axioms Gacs.Paper.Frontier.Stage.BodyStrip.ends
#print axioms Gacs.Paper.Frontier.Stage.BodyStrip.climbs
