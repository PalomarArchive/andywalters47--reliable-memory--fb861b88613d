module

public import Gacs.Paper.Frontier.ReceiptEarly

/-! §18.1. Select the first violation on a finite interval of columns, admitting simultaneous changes and arbitrary phases. Only the history up to the reported violation is used. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Fourteen Fifteen Seventeen
variable {S : Type} {h : History ℤ S} {x : ℕ → ℤ} {w v : Time} {n : ℕ}

theorem firstAcross (rc : rightConstant h) (fin : finiteSwitches h)
    (P : ℕ → S → Prop) (start : ∀ i ≤ n, P i (h (x i) w))
    (bad : ∃ i ≤ n, ∃ t ∈ Set.Icc w v, ¬P i (h (x i) t)) :
    ∃ t, w < t ∧ t ≤ v ∧ (∃ i ≤ n, switch h (x i) t ∧ ¬P i (h (x i) t)) ∧
      ∀ i ≤ n, ∀ u ∈ Set.Ico w t, P i (h (x i) u) := by
  let B : Set Time := {t | w < t ∧ t ≤ v ∧ ∃ i ≤ n, switch h (x i) t ∧ ¬P i (h (x i) t)}
  have small : B.Finite := by
    have all := (Set.finite_Iic n).biUnion (fun i _ => fin (x i) v)
    apply all.subset
    rintro t ⟨_,y,i,limit,atT,_⟩
    exact Set.mem_biUnion limit ⟨y,atT⟩
  obtain ⟨i,low,t,win,hit⟩ := bad
  obtain ⟨b,wb,bt,step,changed,_⟩ := firstExit rc fin win.1 (start i low) hit
  have used : small.toFinset.Nonempty :=
    ⟨b,small.mem_toFinset.mpr ⟨wb,bt.trans win.2,i,low,step,changed⟩⟩
  let T := small.toFinset.min' used
  have event : T ∈ B := small.mem_toFinset.mp (Finset.min'_mem _ _)
  refine ⟨T,event.1,event.2.1,event.2.2,?_⟩
  intro k kn u early
  by_contra fail
  obtain ⟨q,wq,qu,action,gone,_⟩ := firstExit rc fin early.1 (start k kn) fail
  have mem : q ∈ B :=
    ⟨wq,(qu.trans early.2.le).trans event.2.1,k,kn,action,gone⟩
  exact (qu.trans_lt early.2).not_ge (Finset.min'_le _ _ (small.mem_toFinset.mpr mem))

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

