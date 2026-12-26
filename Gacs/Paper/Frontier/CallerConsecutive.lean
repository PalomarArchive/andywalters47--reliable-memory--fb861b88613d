module

public import Gacs.Paper.Frontier.CallerDemand
public import Gacs.Paper.Frontier.CallerClipRail

/-! §§16.4,19.5 → §20.2. Use the old accepted capture and the intervening high row. On a clear band there is a first decision time. If undoomed, the frozen-prefix and capture results apply up to the date of the next actual read. No future continuation of the dry band is required. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}


open Stage Stage.Pending
variable {p₀ : Design} {δ : ℝ} {j : Stage p₀ δ} (e : j.Pending)
    {w z t b : Time} (d : e.Successive w z t)
    (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (dry : j.clearBand e.y (leadIn j.s w) t)
include d

theorem early (cost : 3*j.s.high ≤ w) : lowRow j.r j.h e.y (seedAt j.s w) :=
  (d.repeated.old.1.1.2.1 _ (le_self_add.trans (seed_date cost).le) (seed_date cost).ge).2

theorem firstTime {b : Time} (go : e.atDecision w b) : seedAt j.s w + j.s.high ≤ b :=
  (add_le_add le_rfl (by rw [two_mul];exact le_self_add)).trans
    ((seed_date d.initial).le.trans go.1.1)

include f room dry

theorem reaches : ∃ b ≤ z, e.atDecision w b := by
  have lt := d.repeated.past
  have step := d.repeated.step
  have l : seedAt j.s w ≤ z := le_self_add.trans ((seed_date d.initial).le.trans lt.le)
  have h : ¬j.belowAt e.y (j.s.Q/2) z := by
    have q := d.repeated.late
    unfold belowAt
    change 4*j.s.U ≤ 4*(stateRow j.r j.h e.y z (j.s.Q/2)).age.val + 3*j.s.Q at q
    omega
  rcases e.sweep f room d.repeated.old.1.1 d.initial (lt.trans step).le dry with r|⟨b,_,hit⟩
  · exact False.elim (h (r.2.2.2.2.2.2 _ ⟨l,step⟩))
  exact ⟨b,le_of_not_gt (fun bad => h (hit.1.2.2.2.2.2.2 _ ⟨l,bad⟩)),hit⟩

theorem clipped (stop : t ≤ e.v) (bz : b ≤ z)
    (go : e.atDecision w b) (alive : j.undoomed e.y b) :
    Clip j e.y (seedAt j.s w) b t (j.s.Q/2) := by
  have time := firstTime e d go
  have bt := bz.trans d.repeated.step.le
  have body := e.body f go.1.2
  have dry' : j.clearBand e.y (seedAt j.s w) t :=
    fun y q c l g => dry y q c (le_self_add.trans_lt l) g
  have safe : j.pitchGuard e.y (seedAt j.s w) t :=
    j.pitch_dry dry le_rfl ((le_self_add.trans time).trans bt)
      (e.from_capture (room_of_width _ room) d.repeated.old.1.1 d.initial
        (d.repeated.past.trans d.repeated.step).le).2.2.2.1
  refine ⟨room,body.localize,go.2.1,go.2.2,alive,bt,.inl ?_,j.outer_rim dry',safe⟩
  by_contra! short
  have band : j.clearBand e.y (seedAt j.s w) (splitEnd j.s b) :=
    fun y q c l g => dry' y q c l (g.trans (add_le_add_left short.le _))
  obtain ⟨l,c,near,lt,bound,_,_,fresh⟩ :=
    body.physical_capture room go.2.1 band go.2.2 alive
  have after : w < l := lt_of_add_lt_add_right ((go.delay d.initial).trans_lt near)
  exact (bound.trans_lt short).ne (d.next c (after.trans lt) (bound.trans (short.le.trans stop)) fresh)


end
end Gacs.Paper.Frontier.Caller
