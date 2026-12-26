module

public import Gacs.Paper.Frontier.ShelterWidth

/-! A band disjoint from the charged impact has a genuinely
intact body, including the one-pitch rim and all required call tests.
Only the recovery obligation for the actual closed pair is used. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
variable {D : Design} {δ : ℝ} {j : Stage D δ} (e : j.RecoveryWindow)
    {r k : Fin 3} {i : ℕ} {t v a b : Time}

variable {e}

theorem Gate.sound (z : Ascent e i t) (room : 400000000 ≤ j.s.plan.R)
    {m n : ℕ} (x : Gate e i t m a) (y : Gate e i t n b) (_order : a < b)
    (dry : ¬risk e a b) :
    j.RimStrip e.y a b i ∧ (∀ u ∈ Set.Icc a b, members j.r j.h e.y u) ∧
    ∀ w, smudge j.s j.L j.h e.y e.a w → w ≤ b+3*j.s.high → w+60000000*j.s.high < a := by
  have early := x.lo.le
  have late := y.hi.le.trans z.date.2
  have outside (w : Time) (hit : smudge j.s j.L j.h e.y e.a w)
      (high : w ≤ b+3*j.s.high) : w+60000000*j.s.high < a :=
    lt_of_not_ge fun h => dry ⟨w,hit,high,h⟩
  have none (w : Time) (low : a < w+4*j.s.high) (high : w ≤ b+3*j.s.high)
      (hit : smudge j.s j.L j.h e.y e.a w) : False :=
    (outside w hit high).not_ge (low.le.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 60000000) zero_le) w))
  have full (u : Time) (d : u ∈ Set.Icc a b) : members j.r j.h e.y u := by
    by_contra bad
    obtain ⟨w,h,upper,lower⟩ := (z.measured u
      ⟨early.trans d.1,d.2.trans y.hi.le⟩).2.2 bad
    exact dry ⟨w,h.2,upper.trans (add_le_add_left d.2 _),d.1.trans lower⟩
  have data := e.watch_clear (a:=a) (b:=b) (early.trans le_self_add) late none
  have rim : j.rimClear e.y a b := by
    rintro y ⟨k,on,near⟩ v lo hi
    apply Fourteen.cover
    rintro w low high ⟨z,side,bad⟩
    change v < w+4*j.s.high at low
    change w ≤ v+3*j.s.high at high
    have edge : 25*|y-Nineteen.place j.s e.y k| ≤ (j.s.next.B:ℤ) := by
      rw [(limits j.s).1,Nat.cast_mul]
      have size : (25:ℤ) ≤ j.s.Q := by have := (stages j.s).1;omega
      exact mul_le_mul (by omega) near (abs_nonneg _) (by omega)
    have close : |z-y| ≤ 5*(j.s.B:ℤ) := by
      rw [Ten.in_I] at side
      simp only [ite_true,show j.M.B = j.s.B from rfl] at side
      rw [abs_eq_max_neg]
      omega
    have lower := (le_self_add.trans lo.le).trans_lt low
    have upper := high.trans (add_le_add_left hi _)
    exact none w lower upper ⟨z,test_band on edge close,⟨e.early w
      ((early.trans_lt lower).trans_le (by gcongr;norm_num)),
      upper.trans ((add_le_add_left late _).trans e.stop)⟩,bad⟩
  exact ⟨⟨Gap15.affordable room,z.core.inner,rim,data,fun u d _ => full u d,
      fun u d => (z.young u ⟨early.trans d.1,d.2.trans y.hi⟩).below⟩,
    full,outside⟩

theorem Band.openBody (z : Ascent e i t) (room : 400000000 ≤ j.s.plan.R)
    (p : Band e i t r a b) (dry : ¬ risk e a b) : cleanSpan e i r := by
  exact ⟨a,b,p.left.lo.le,p.order,p.right.hi.le.trans z.date.2,p.left.age,p.right.age,
    Gate.sound z room p.left p.right p.order dry⟩

theorem across : SpanGoal := by
  intro D δ j e room first force repair
  obtain ⟨i,t,z⟩ := climb e room first force repair
  choose a b band using z.bands room
  refine ⟨i,z.core,?_⟩
  by_cases h : ∃ r : Fin 3, risk e (a r) (b r)
  · obtain ⟨k,hit⟩ := h
    refine ⟨k,fun r ne => Band.openBody z room (band r) ?_⟩
    intro h'
    rcases lt_or_gt_of_ne ne with u|u
    · exact single z room (band r) (band k) u h' hit
    · exact single z room (band k) (band r) u hit h'
  · exact ⟨0,fun r _ => Band.openBody z room (band r) (fun bad => h ⟨r,bad⟩)⟩

/-- The actual paired-switch case consumes the same physical argument. -/
theorem covered : ProtectedGoal := by
  intro D δ j e room safe repair
  let q := completed e
  have visible : protectedReads j.r j.h := fun _ _ =>
    transparent j.r j.h j.gridline j.ground.regular safe
  exact across q.window room (captured_first j.gridline visible e.openAt e.event)
    (fun _ site => q.forced_late site safe) repair

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter


