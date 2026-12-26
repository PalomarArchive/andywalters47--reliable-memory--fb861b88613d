module

public import Gacs.Paper.Frontier.WorkBandDirection

/-! §16.4 → §20.2. On any occupied paired task, unanimous retirement rules out an accepted or rejected terminal candidate. The real decoder has expired. No assumption of a pending long wait, a failed vote or a later vacancy. -/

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

variable (j : Stage D δ) (e : j.Task)
variable (b : Stretch j e.x lo hi pivot) (room : Lift21.wideEnough ≤ j.s.plan.R)
  (init : j.startBirth) (date : e.u ≤ hi) (last : hi ≤ e.v)
  (paid : lo + (lead j.s:Time)*j.s.high ≤ hi)
  (dry : j.rimClear e.x lo e.v)
include b room init date last paid dry

theorem expiry (bye : Doom.agreed j e.x hi) :
    ¬Doom.supportedAt j e.x e.v := by
  rintro ⟨u,endAt,near,valid⟩
  have upper : protectedReads j.r j.h :=
    fun _ _ => Nineteen.transparent j.r j.h j.gridline j.ground.regular
      (j.guarded_handover room init)
  have stamp : (choices j.r j.h e.x ⌊e.v⌋₊).Nonempty := by
    obtain ⟨n,rfl⟩ := grid_candidate j.r j.h e.x j.gridline valid
    exact ⟨n,(in_choices j.r j.h e.x).mpr ⟨endAt,near,valid⟩⟩
  have fresh := Nineteen.latest j.r j.h e.x j.gridline _ stamp
  have terminal := Twenty.captured_final j.gridline upper e.openAt e.event fresh
  rw [terminal_date j.gridline upper e.openAt e.event fresh] at terminal
  refine Doom.settled_exit e.x b.strip room ?_ paid dry b.late bye ⟨last,terminal.2.1⟩
  intro t pos
  rcases pos.2.eq_or_lt with rfl|lt
  · exact ⟨u,endAt,near,valid⟩
  have stored := Fourteen.throughout (right_discrete (decoded_grid j.r j.h j.gridline))
    e.event.2.2.1 (date.trans pos.1) lt
  have live := e.event.2.1
  rw [← stored] at live
  obtain ⟨v,h,_⟩ := Nineteen.actual j.r j.h j.gridline live
  exact ⟨v,h.1,h.2.1,h.2.2.1⟩

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
