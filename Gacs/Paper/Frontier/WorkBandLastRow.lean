module

public import Gacs.Paper.Frontier.WorkBandVacated
public import Gacs.Paper.S19.AnchorCost
public import Gacs.Paper.S19.Continuity

/-! §19.5. A continuing cohort at the end of a directly clean task forces the terminal stamp, even if clocks are split. -/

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

theorem terminal (j : Stage D δ) (e : j.Task)
    (room : Lift21.wideEnough ≤ j.s.plan.R) (init : j.startBirth)
    (clear : e.clearWork) (row : cohort j.r j.h e.x e.v) :
    candidate j.r j.h e.x e.v := by
  have safe : protectedReads j.r j.h := fun _ _ =>
    Nineteen.transparent j.r j.h j.gridline j.ground.regular (j.guarded_handover room init)
  have date := (Twenty.first j.r j.h e.event).1.trans e.event.2.2.1.1.le
  have ready : Nineteen.reserve j.s j.L j.h e.x e.v :=
    reserve_search (Pending.room_of_width _ room) clear date e.event.2.2.2
      le_rfl le_self_add le_rfl le_self_add
  obtain ⟨u,uv,near,valid⟩ := row.latest (M:=j.M) j.ground.regular rfl rfl rfl j.ground.tests ready
  have lt : j.s.high ≤ Nineteen.lookback j.s := by
    have size := (stages j.s).1
    change j.s.high ≤ ↑(2*j.s.Q*upper j.s.plan.R j.s.n)
    rw [Nat.cast_mul]
    exact le_mul_of_one_le_left zero_le (by exact_mod_cast (by omega : 1 ≤ 2*j.s.Q))
  have stamp : (choices j.r j.h e.x ⌊e.v⌋₊).Nonempty := by
    obtain ⟨n,rfl⟩ := grid_candidate j.r j.h e.x j.gridline valid
    exact ⟨n,(in_choices j.r j.h e.x).mpr ⟨uv,near.trans_le (add_le_add_right lt _),valid⟩⟩
  have fresh := Nineteen.latest j.r j.h e.x j.gridline _ stamp
  have result := fresh.2.2.1
  rw [terminal_date j.gridline safe e.openAt e.event fresh] at result
  exact result

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
