module

public import Gacs.Paper.Frontier.WorkBandCycleGoal

/-! §20.2. Derive both boundary entries on the same history. Receipt of the actual installed vote suffices for the return or exit check. This step changes no clock or geometry condition. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Cycle

variable (j : Stage D δ) (e : j.Task) (safe : protectedReads j.r j.h)
include safe

theorem entering : Entry j e.x e.u := by
  have atStart := Twenty.captured_first j.gridline safe e.openAt e.event
  have stored : decoded j.r j.h e.x e.u = content j.r.tracks (block j.s j.L j.h e.x e.u) :=
    e.before.2.2.trans (Nineteen.retained_at j.gridline atStart.self)
  exact ⟨atStart,e.before.2.1,stored ▸ e.event.2.1⟩

theorem departing {z : j.U.S} (h : Twenty.finish j.r j.h e.x e.a e.v z) :
    decoded j.r j.h e.x e.v = z ∧
    (z = j.U.L.vacancy.vac ∨
      (Entry j e.x e.v ∧ content j.r.tracks (block j.s j.L j.h e.x e.v) = z)) := by
  have m := (Twenty.first j.r j.h e.event).1.trans e.event.2.2.1.1.le
  have paid : 0 < Nineteen.lookback j.s := by
    have := (stages j.s).1
    have := (scales_pos j.s.plan.large j.s.n).2.2
    unfold Nineteen.lookback
    positivity
  have clear := read_prior j.r j.h safe e.openAt m e.event.2.2.2 e.v le_rfl
    (lt_add_of_pos_right _ (by positivity))
  have eq := Twenty.finish_reads j.r j.h e.x e.a e.v j.gridline e.openAt safe e.event clear h
  refine ⟨eq,or_iff_not_imp_left.mpr ?_⟩
  intro nonzero
  obtain ⟨last⟩ := h.resolve_left (fun k => nonzero k.1)
  have when₀ := terminal_date j.gridline safe e.openAt e.event last.latest
  have last' := last.latest
  rw [when₀] at last'
  have atEnd := Twenty.captured_final j.gridline safe e.openAt e.event last'
  have stored : content j.r.tracks (block j.s j.L j.h e.x e.v) = z :=
    (Nineteen.retained_at j.gridline atEnd.self).symm.trans
      ((at_last j.r j.h j.gridline last' clear.1 clear.2).symm.trans eq)
  have accepted : Nineteen.accepted j.r.tracks (block j.s j.L j.h e.x e.v) := by
    by_contra failed
    exact nonzero (stored.symm.trans (Nineteen.content_vacant j.r.tracks failed))
  have live : j.U.L.present z := by
    by_contra dead
    exact nonzero (stored.symm.trans (Twenty.exact_word j.r (D.wire j.n).standard _
      (fun up => dead (Eq.mp (congrArg j.U.L.present stored) up))))
  exact ⟨⟨atEnd,accepted,stored.symm ▸ live⟩,stored⟩

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
