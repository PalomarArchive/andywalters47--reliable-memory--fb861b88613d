module

public import Gacs.Paper.Frontier.ReceiptSpoolCommit

/-! §18.1. Finite physical switch dates on the two strips, with no assumption on tie breaking or phase. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Twelve
open Gacs.Paper.Uniform.Live.Mail.Drain
namespace Spool
open Mark
set_option maxRecDepth 3200

theorem allDates {A : Type} (h : History ℤ A) (axis : ℤ → ℤ) (q : ℤ) {lo hi : Time}
    (fin : finiteSwitches h) (P : Time → Prop) (first : P lo)
    (step : ∀ v t, lo ≤ v → v < t → t ≤ hi →
      (∀ i, inside q i → ∀ w, v < w → w < t → ¬switch h (axis i) w) →
      P v → P t) (t : Time) (atT : t ∈ Set.Icc lo hi) : P t := by
  let E := {w | lo < w ∧ w ≤ t ∧ ∃ i, inside q i ∧ switch h (axis i) w}
  have few : E.Finite := by
    apply ((Set.finite_Icc (0:ℤ) (2*q)).biUnion (fun i _ => fin (axis i) t)).subset
    rintro w ⟨_,endAt,i,⟨a,b⟩,atW⟩
    exact Set.mem_biUnion (show i ∈ Set.Icc (0:ℤ) (2*q) from ⟨a,by omega⟩) ⟨endAt,atW⟩
  let D := insert lo (insert t E)
  have dates : D.Finite := (few.insert t).insert lo
  have limited : D ⊆ Set.Icc lo t := by
    intro w on
    rcases Set.mem_insert_iff.mp on with rfl|on
    · exact ⟨le_rfl,atT.1⟩
    rcases Set.mem_insert_iff.mp on with rfl|e
    · exact ⟨atT.1,le_rfl⟩
    exact ⟨e.1.le,e.2.1⟩
  by_contra bad
  let B := {w ∈ D | ¬P w}
  have bd : B.Finite := dates.subset (fun _ w => w.1)
  have someBad : bd.toFinset.Nonempty := ⟨t,bd.mem_toFinset.mpr ⟨by simp [D],bad⟩⟩
  let z := bd.toFinset.min' someBad
  have atZ : z ∈ B := bd.mem_toFinset.mp (Finset.min'_mem _ _)
  have zz := limited atZ.1
  have positive : lo < z := zz.1.lt_of_ne (by intro eq;exact atZ.2 (eq ▸ first))
  let C := {w ∈ D | w < z}
  have cd : C.Finite := dates.subset (fun _ w => w.1)
  have prior : cd.toFinset.Nonempty := ⟨lo,cd.mem_toFinset.mpr ⟨by simp [D], positive⟩⟩
  let v := cd.toFinset.max' prior
  have vZ : v ∈ C := cd.mem_toFinset.mp (Finset.max'_mem _ _)
  have priorOK : P v := by
    by_contra fail
    exact vZ.2.not_ge (Finset.min'_le _ _ (bd.mem_toFinset.mpr ⟨vZ.1,fail⟩))
  apply atZ.2
  apply step v z (limited vZ.1).1 vZ.2 (zz.2.trans atT.2) _ priorOK
  intro i on w after before atW
  have located : w ∈ E := ⟨(limited vZ.1).1.trans_lt after,before.le.trans zz.2,i,on,atW⟩
  have earlier : w ∈ C := ⟨Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ located),before⟩
  exact after.not_ge (Finset.le_max' _ _ (cd.mem_toFinset.mpr earlier))

end Spool

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
