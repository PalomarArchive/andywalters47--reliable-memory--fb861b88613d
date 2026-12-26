module

public import Gacs.Paper.Frontier.ReceiptCoilSheet

/-! §18.1. Insert observations between arbitrary neighboring dates before simultaneous updates. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Twelve
open Gacs.Paper.Uniform.Live.Mail.Drain
namespace Coil
open Spool.Mark ClearLine
set_option maxRecDepth 3200
set_option maxHeartbeats 700000

variable {d q i : ℤ} {x : Time → Lane} {s : Time → Sheet} {b : Sheet} {lo v t : Time}

theorem Log.append (prior : Log d q x s lo v)
    (step : v < t)
    (quiet : ∀ u, v ≤ u → u < t → Ready d q (x u) (s v))
    (new : Ready d q (x t) b) (pay : ∀ u, Changes d q x u t (s v) b) :
    ∃ s', Log d q x s' lo t ∧ s' t = b := by
  let z := fun u => if u=t then b else s (min u v)
  have last : z t = b := ite_eq_left rfl
  have pre (u : Time) (early : u < t) : z u = s (min u v) := ite_eq_right early.ne
  have now (u : Time) (after : lo ≤ u) (early : u < t) : Ready d q (x u) (z u) := by
    rw [pre _ early]
    rcases le_total u v with l|l
    · rw [min_eq_left l]; exact prior.data _ ⟨after,l⟩
    rw [min_eq_right l]
    exact quiet u l early
  refine ⟨z,⟨?_,?_⟩,last⟩
  · rintro u ⟨left,right⟩
    rcases right.eq_or_lt with rfl|earlier
    · rwa [last]
    exact now _ left earlier
  intro u w left order right
  rcases right.eq_or_lt with rfl|earlier
  · rw [last]
    rcases order.eq_or_lt with rfl|e
    · rw [last]; exact new.self _
    rw [pre _ e]
    rcases le_total u v with past|past
    · rw [min_eq_left past]
      exact (prior.moves _ _ left past le_rfl).thenStep
        (prior.data u ⟨left,past⟩) past step (pay v)
    rw [min_eq_right past]
    exact pay u
  have zw := now w (left.trans order) earlier
  rw [pre _ earlier] at zw
  rw [pre _ earlier,pre _ (order.trans_lt earlier)]
  rcases le_total w v with older|newer
  · rw [min_eq_left older,min_eq_left (order.trans older)]
    exact prior.moves u w left order older
  rw [min_eq_right newer] at zw ⊢
  rcases le_total v u with recent|old
  · rw [min_eq_right recent]
    exact zw.self u
  rw [min_eq_left old]
  rcases newer.eq_or_lt with rfl|gap
  · exact prior.moves u _ left old le_rfl
  exact (prior.moves u _ left old le_rfl).thenStep
    (prior.data u ⟨left,old⟩) old gap (zw.self _)


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


