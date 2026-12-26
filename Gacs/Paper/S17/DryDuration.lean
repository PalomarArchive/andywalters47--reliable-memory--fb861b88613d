module

public import Gacs.Paper.S17.SettledStart

/-! §20.2. A real closed query with no physical damage pays the full lower duration. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

namespace Stage.Closed
open Fifteen
variable {p : Design} {d : ℝ} {j : Stage p d} (e : j.Closed) {side : Bool}

/-- Obtain the trace required by the lower work-period bound.
The sole global inputs are size and the physical handover lemma.
Dry histories require no assumptions on auxiliary writer data,
previous pin validity, approach to Finish or uncharged clearance. -/
theorem dry_duration (room : 400000000 ≤ j.s.plan.R)
    (safe : handover j.r j.h)
    (dry : ∀ t, ¬Twenty.smudge j.s j.L j.h e.y e.a t) :
    Nonempty (Fast j.r j.h j.c j.M e.u e.v) := by
  have grid := Nineteen.grid p.qread j.w j.n
  have visible : Twenty.protectedReads j.r j.h :=
    fun _ _ => transparent j.r j.h grid j.ground.regular safe
  have f := captured_first grid visible e.centered.1 e.centered.2
  let z := e.u-2*j.s.high
  have eq : z+2*j.s.high = e.u := tsub_add_cancel_of_le (e.after_start f).le
  have earlier (t : Time) (b : z ≤ t) : e.u ≤ t+2*j.s.high :=
    eq.ge.trans (add_le_add_left b _)
  have warm : j.warmRow e.y z e.v := by
    intro t q short
    have endAt : t < e.u := short.trans_eq eq
    exact (f.2.1 _ endAt.le (earlier _ q.1)).1
  have scale : 4*j.s.high ≤ j.s.next.high := le_add_self.trans (look_margin _)
  have clean : j.pitchGuard e.y z e.v :=
    fun k on w g => DateProof.past_guard (M:=j.M) rfl rfl rfl scale e.centered.2 dry
      _ on w (earlier _ g.1) g.2
  have l : z+j.M.P.upper ≤ e.u := by
    apply le_trans _ eq.le
    change z+j.s.high ≤ z+2*j.s.high
    rw [two_mul]
    exact add_le_add_right le_self_add _
  have low := e.slot_young room f false
  rcases e.reset_or_fast (side:=false) (Gap15.affordable room) le_rfl le_rfl l
    (fun t h => e.prior_low f false h.2.le (earlier t h.1)) (by omega) warm clean with stay|paid
  · have since : z ≤ e.u := le_self_add.trans l
    obtain ⟨w,b,g,row,hi⟩ := e.late_or_missing room safe
      (fun t q => (stay t ⟨since.trans q.1,q.2⟩).1)
    exact False.elim ((stay _ ⟨since.trans b.le,g.le⟩).2.not_ge (e.slot_late row hi false))
  exact paid

end Stage.Closed

end
end Gacs.Paper.Frontier
