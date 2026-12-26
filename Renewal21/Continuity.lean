module

public import Gacs.Paper.Frontier.WorkBandAllJobsRetire
public import Renewal21.Opening
public import Dry21.Occupied
public import Gacs.Paper.Frontier.CallerClipKeep

/-! §§19.5 and 20.2. For each queried date choose the last strict capture.
A continuing ballot covers the date or forces a newer strict capture.
Only after recovering the entire cohort do we renew the reader. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage WorkBand WorkBand.Cycle
open Gacs.Paper.Uniform
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000

variable {g : Goal} {j : MachineStage g} {o : ℤ} {a t v u w : Time}


theorem after_anchor (r : j.DryAnchor o a u v) (ut : u ≤ t) (tv : t ≤ v)
    (last : ∀ q, u < q → q < t → ¬captures j.r j.h o q) :
    Nineteen.cohort j.r j.h o t := by
  have room := Assembly.receiver.room g
  have fund : Gap15.funded j.s := Gap15.affordable (le_trans (by decide) room)
  rcases r.open_or_late room fund ut tv with row|⟨lo,hi,uh,ht,dry,paid,b,continues⟩
  · exact row
  have unanimous := trueRetirement (Ribbon.receiver305 g) j b
  have up : j.undoomed o hi := fun i on =>
    Bool.eq_false_iff.mpr (fun yes => unanimous (Doom.divide ⟨i,on,yes⟩ continues))
  rcases le_or_gt t (splitEnd j.s hi) with early|late
  · have clear : j.clearBand o lo t :=
      fun y h z l k => dry y h z l (k.trans (add_le_add_left tv _))
    have clip : Caller.Clip j o lo hi t (j.s.Q/2) :=
      ⟨room,b.strip,paid,b.late,up,ht,.inl early,j.outer_rim clear,untilEnd b clear⟩
    exact (clip.alive t ⟨ht,le_rfl⟩).1
  have band : j.clearBand o lo (splitEnd j.s hi) :=
    fun y h z l k => dry y h z l (k.trans (add_le_add_left (late.le.trans tv) _))
  obtain ⟨q,next,stop,cap⟩ := postCut b room paid band up
  exact (last q (uh.trans next) (stop.trans_lt late) cap).elim

theorem renewed_rows (r : j.DryAnchor o a u v) :
    ∀ t ∈ Set.Icc u v, Nineteen.cohort j.r j.h o t := by
  intro t ht
  rcases ht.1.eq_or_lt with e|lt
  · exact e ▸ r.first.1.2.2
  obtain ⟨w,uw,wt,stamp,last⟩ := j.latest_before r.first lt
  exact after_anchor (r.restart uw (wt.trans_le ht.2) stamp) wt.le ht.2 last

theorem renewed_links (r : j.DryAnchor o a u v) : linkedDates j.r j.h o u v := by
  have date : a+56000001*j.s.high ≤ u := by
    simpa only [clockDate,Nat.cast_ofNat] using
      (clockDate_mono j.s a (by decide : 56000001 ≤ 56000010)).trans r.early
  apply Nineteen.cohort.link (M:=j.M) r.first.1 j.ground.regular rfl rfl rfl j.ground.tests
    (renewed_rows r)
  rintro t ht z l k ⟨y,i,h⟩
  have bound := lt_of_add_lt_add_right ((date.trans ht.1).trans_lt l)
  refine r.dry y ?_ z (bound.trans_le le_self_add) (k.trans (add_le_add_left ht.2 _)) h
  rw [Ten.in_I] at i
  simp only [Bool.false_eq_true,ite_false] at i
  change 10*o-1*(j.s.next.B:ℤ) ≤ 10*y ∧ 10*y < 10*o+11*(j.s.next.B:ℤ) at i
  unfold Stage.reach
  omega

end
end Gacs.Paper.Frontier.Cradle.Glass
