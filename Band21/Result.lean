module

public import Band21.Pin
public import Band21.Service
public import Gacs.Paper.S14.Serve

/-! A full Mark cannot persist through the entire dry service interval.
The stock exclusion already proved for a single broken row then applies. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15
open Seventeen.Locus WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 6000

variable {g : Goal} {j : MachineStage g} {o : ℤ} {d v : Time}

theorem stock_late {x : ℤ} {t : Time}
    (h : Mature (atCell j.A ⟨x,t⟩) (12000*j.s.Q)) : (j.data x t).late := by
  have f : funded j.s := affordable (le_trans (by decide) (Assembly.receiver.room g))
  have size := (stages j.s).1
  have budget := f.fit.2.2
  unfold shrinkAges at budget
  have age : j.s.U-1 ≤ (j.data x t).core.val.age.val+12000*j.s.Q := h.age
  have l : stopAt j.s < (j.data x t).core.val.age.val := by omega
  exact ⟨h.live,h.former,f.retrieved.trans_lt l,l,age⟩

theorem band_guard {b : Time} (dry : j.clearBand o d v)
    (lo : bandStart j d ≤ b) (hi : b ≤ v) :
    Fourteen.guard j.M j.h o b true := by
  have paid : d+j.s.high < b := by
    have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
    have large : j.s.high < 56000010*j.s.high :=
      lt_mul_of_one_lt_left pos (by norm_num)
    exact (add_lt_add_of_le_of_lt le_self_add large).trans_le lo
  apply Fourteen.cover
  rintro t low high ⟨z,loc,bad⟩
  have prefix₀ : d < t+3*j.s.high := by
    change b < t+4*j.s.high at low
    rw [show t+4*j.s.high = t+3*j.s.high+j.s.high by ring] at low
    exact lt_of_add_lt_add_right (paid.trans low)
  have inside : j.reach o z := by
    have shape := Ten.in_I.mp loc
    change 10*o-31*(j.s.B:ℤ) ≤ 10*z ∧ 10*z < 10*o+41*(j.s.B:ℤ) at shape
    have h : (31:ℤ)*j.s.B ≤ j.s.Q*(j.s.B:ℤ) :=
      mul_le_mul_of_nonneg_right (by have := (stages j.s).1;omega) (by positivity)
    unfold Stage.reach
    rw [(limits j.s).1,Nat.cast_mul]
    omega
  exact dry _ inside t prefix₀ (high.trans (add_le_add_left hi _)) bad

theorem break_in_band (dry : j.clearBand o d v) (enough : bandEnd j d ≤ v) :
    ∃ p ≤ bandEnd j d, BrokenRow j o d p v := by
  by_contra none
  have holds (b : Time) (lo : bandStart j d ≤ b) (hi : b ≤ bandEnd j d) :
      (j.data o b).late := by
    have someMark : ∃ dye, Splice.Mark j o b dye (12000*j.s.Q) := by
      by_contra! no
      exact none ⟨b,hi,dry,lo,no⟩
    obtain ⟨_,m⟩ := someMark
    have mh := (m 0 (by have := (stages j.s).1;omega)).1
    apply stock_late
    simpa only [Splice.pitch,Nineteen.place,Nat.cast_zero,zero_mul,add_zero] using mh
  have run : Fourteen.IntervalChecks j.M j.h o (bandStart j d) (bandEnd j d) :=
    ⟨j.ground.tests,j.ground.regular.right,j.ground.regular.finite,
      fun b lo hi => (j.ground.letters _ (holds b lo hi).1).1,
      fun _ lo hi => band_guard dry lo (hi.trans enough)⟩
  let work (z : j.L.S) := (j.cell z).2.remaining
  have done : work (j.h o (bandEnd j d)) = 0 := by
    refine Fourteen.ready run (work:=work) (N:=100*j.s.U+265)
      (fun _ => Control.D.remaining_le _) ?_ ?_
    · intro b z lo hi action
      exact (j.physical _ _ _ action).spends (holds b lo hi)
    change bandStart j d+tau (100*j.s.U+265) j.s.high ≤ bandEnd j d
    unfold bandEnd tau
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_right _ zero_le
    rw [←Nat.cast_succ]
    exact Nat.cast_le.mpr (by omega)
  exact (Control.D.remaining_pos _ (holds _ le_self_add le_rfl)).ne' done

theorem dry_spent : DrySpentGoal := by
  intro g j _ _ e _ _ _ _ spent _ d dry z date y home
  obtain ⟨p,early,broken⟩ := break_in_band dry (le_self_add.trans (date.1.trans date.2))
  exact spent _ _ broken z ⟨(add_le_add_left early _).trans date.1,date.2⟩ y home

theorem restore_spent : BandRest → SpentRest := by
  intro rest g j init seen e ord dry renewed fresh spent noEarly
  exact rest g j init seen e ord dry renewed fresh spent noEarly
    (dry_spent g j init seen e ord dry renewed fresh spent noEarly)

theorem band_result : BandGoal := ⟨dry_spent,restore_spent⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
