module

public import Break22.Price

/-! Even after charging the two bridge margins a continuously held
cohort on the shorter dry interval supplies a strict physical capture. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1100000

variable {s : Level} {a b t u v w : Time} {o x y : ℤ} {n k m l : ℕ}

namespace Stage
open Cradle.Glass (BreakCost)
variable {p : Design} {e : ℝ} (j : Stage p e)

open Gap15

theorem break_high (room : Lift21.wideEnough ≤ j.s.plan.R)
    (f : funded j.s) (dry : j.clearBand o a b)
    (hi : b+2*BreakCost j.s = a+j.s.next.high) (early : a+j.s.high ≤ w)
    (late : w ≤ clockDate j.s a (bridgeLimit j.s)) (warm : j.warmStart o w) :
    ∃ t, w+j.s.high < t ∧ splitEnd j.s t < b ∧
      j.BodyStrip o w t (j.s.Q/2) ∧ ¬j.belowAt o (j.s.Q/2) t := by
  have price := break_clock j.s room a b hi
  rw [← clockDate_add,← clockDate_add,Nat.cast_one,one_mul] at price
  obtain ⟨z,date⟩ := exists_add_of_le price
  let d := clockDate j.s a (bridgeLimit j.s)+j.s.high+z
  have stop : d+(bridgeLimit j.s:Time)*j.s.high = b :=
    (add_right_comm _ _ _).trans date.symm
  have end₀ : d ≤ b := le_self_add.trans stop.le
  have wd : w+j.s.high ≤ d := (add_le_add_left late _).trans le_self_add
  have q := (stages j.s).1
  have inner : 0 < j.s.Q/2 ∧ j.s.Q/2+1 < j.s.Q := by omega
  have body (t : Time) (left : w ≤ t) (right : t ≤ d)
      (ok : ∀ v ∈ Set.Ico w t, j.belowAt o (j.s.Q/2) v) :
      j.BodyStrip o w t (j.s.Q/2) := by
    refine j.body_warm_gate f (u:=a) ?_ early left ⟨inner.1,inner.2,?_,ok⟩
    · exact fun y h v l r => dry y h v l
        (r.trans (add_le_add_left (right.trans end₀) _))
    exact fun v h s => (warm v ⟨h.1,s.le⟩).1
  have last : ∃ t ∈ Set.Icc w d, ¬j.belowAt o (j.s.Q/2) t := by
    by_contra! low
    have run := body d (le_self_add.trans wd) le_rfl (fun t h => low t ⟨h.1,h.2.le⟩)
    have on := Nat.lt_of_succ_lt inner.2
    have now := (run.before_cut on wd le_rfl).1
    have bill := fits_join j.s room
    have bad : b+6*j.s.high+2*BreakCost j.s < a+j.s.next.high := by
      apply j.break_tail_bound room (run.approach_end on late wd) (by omega) _
        (j.inside_radius now).le stop.ge
      unfold age
      rw [zero_mul,add_zero]
      exact (Fin.isLt _).le.trans le_self_add
    exact bad.not_ge (hi.ge.trans (add_le_add_left le_self_add _))
  obtain ⟨t,wt,td,high,low⟩ := j.find_high (warm w ⟨le_rfl,le_self_add⟩).2 last
  have later : w+j.s.high < t := by
    by_contra! h
    exact high (warm t ⟨wt.le,h.trans (by rw [two_mul]; exact add_le_add_right le_self_add _)⟩).2.early
  refine ⟨t,later,?_,body t wt.le td low,high⟩
  have := (stages j.s).1
  have steps : splitSpan j.s+1000000000008 < bridgeLimit j.s := by unfold splitSpan bridgeLimit; omega
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  exact (add_lt_add_of_le_of_lt td (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr steps) pos)).trans_eq stop

theorem break_capture (room : Lift21.wideEnough ≤ j.s.plan.R)
    (f : funded j.s) (dry : j.clearBand o a b) (hi : b+2*BreakCost j.s = a+j.s.next.high)
    (held : ∀ t ∈ Set.Icc a b, Nineteen.cohort j.r j.h o t) :
    ∃ c, clockDate j.s a 56000010 < c ∧ c < b ∧ captures j.r j.h o c := by
  have paid : clockDate j.s a (bridgeLimit j.s) ≤ b :=
    (clockDate_mono _ _ (by omega)).trans (break_clock j.s room a b hi)
  obtain ⟨w,leadIn,late,warm⟩ := j.warm_inside room f dry paid held
  have early : a+j.s.high ≤ w := by
    apply le_trans _ leadIn
    simpa only [clockDate,Nat.cast_one,one_mul] using
      clockDate_mono j.s a (by decide : 1 ≤ 56000010)
  obtain ⟨t,later,soon,run,high⟩ := j.break_high room f dry hi early late warm
  have open₀ := (warm (w+j.s.high) ⟨le_self_add,by
    rw [two_mul]; exact add_le_add_right le_self_add _⟩).2
  have long := run.reached later.le open₀ high
  obtain ⟨d,date⟩ := exists_add_of_le long
  have e : w+d+(lead j.s:Time)*j.s.high = t := (add_right_comm _ _ _).trans date.symm
  have aw := le_self_add.trans early
  have finish : j.FinishSpan o (w+d) t (j.s.Q/2) :=
    ⟨room,run.shorten le_self_add,(j.lead_date _).trans e,high,
      fun y h v l r => dry y h v ((aw.trans le_self_add).trans_lt l)
        (r.trans (add_le_add_left soon.le _)),
      fun v h => held v ⟨(aw.trans (le_self_add.trans later.le)).trans h.1,h.2.trans soon.le⟩⟩
  obtain ⟨z,c,tz,zc,ct,_,_,word⟩ := finish.capture
  exact ⟨c,leadIn.trans_lt ((lt_of_add_lt_add_right (later.trans tz)).trans zc),
    ct.trans_lt soon,word⟩

end Stage
end
end Gacs.Paper.Frontier

