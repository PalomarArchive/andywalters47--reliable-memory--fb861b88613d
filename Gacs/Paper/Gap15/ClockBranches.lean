module

public import Gacs.Paper.Gap15.ClockGuardShelf

/-! G · §16.4 → §20.2. Four physical explanations remain for an unpaid long wait. Missing initial regularity, a late danger, an interruption near Finish, or a genuine member-guard injury with a protected central reserve but no two-dwell restart. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


/-- One clear prefix reaches the late band soon before damage.
The actual upper-limit clock may already have crossed the threshold. -/
def atRisk :=
  ∃ a t b u m, e.u+j.s.high ≤ a ∧ a+2*j.s.high ≤ t ∧
    t ≤ b ∧ Doom.pricedEnd j e.y t b ∧ b ≤ u ∧ u ≤ b+36*j.s.high ∧
    e.interval a t m ∧ ¬e.reserveAt t m ∧
    j.clearBand e.y e.u b ∧ j.clearBand e.y u e.v ∧
    t+(bridgeLimit j.s:Time)*j.s.high < e.v ∧
    ∃ z w, j.strike e.y e.u e.v z w

/-- Actual damage near an occupied pitch, with a full ordinary left
interval and a protected interior through the entire service window. -/
structure Interrupted (a b u : Time) (m : ℕ) : Prop where
  start : e.u+j.s.high ≤ a
  warm : a+2*j.s.high ≤ b
  left : e.interval a b m
  low : e.reserveAt b m
  jump : b ≤ u
  span : u ≤ b+36*j.s.high
  right : j.clearBand e.y u e.v
  time : b+62000000*j.s.high ≤ e.v
  damage : ∃ k < j.s.Q, ∃ t ∈ Set.Ioc b (u+3*j.s.high), ∃ z w,
    j.strike e.y e.u e.v z w ∧ |z-Nineteen.place j.s e.y k| ≤ 5*(j.s.B:ℤ) ∧
    ¬guard j.M j.h (Nineteen.place j.s e.y k) t true
  survived : ∃ i, Core j.s i ∧ e.serviceBand b i
  lost : ¬e.restored b u

inductive Trouble : Prop
  | dimmed (u : Time) (g : e.dim u) : Trouble
  | late (u a b : Time) (m : ℕ) (lo : e.u ≤ u) (hi : b ≤ e.v)
      (date : u+j.s.high ≤ a) (dry : j.clearBand e.y u b)
      (start : e.twoWarm a b m) (bad : e.lateObstruction a b m) : Trouble
  | threatened (risk : e.atRisk) : Trouble
  | lost (a b u : Time) (m : ℕ) (hurt : e.Interrupted a b u m) : Trouble

theorem first_block (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (unpaid : e.unresolved) (start : e.u ≤ u)
    (early : u ≤ windowEnd j.s e.u + 36*j.s.high) (dry : j.clearBand e.y u e.v) :
    e.Trouble := by
  have budget := paid_area j.s room early
  have tv := budget.1.trans (budget.2.trans unpaid.1.1.le)
  by_cases regular : e.opens u (windowEnd j.s u)
  · obtain ⟨a,k,lo,hi,seed⟩ := opens.extend e regular tv
    refine .late u a e.v k start le_rfl lo dry seed ?_
    refine (e.warm_piece f room dry start le_rfl lo seed).resolve_left ?_
    rintro ⟨t,_,cost,run,_⟩
    exact unpaid.2.1 ⟨a,t,k,hi.trans budget.1,cost.limit,run⟩
  exact .dimmed u (e.dim_of_missing (room_of_width j.s room) start tv
    (fun z g t l h => dry z g t l (h.trans (add_le_add_left tv _))) regular)


end Stage.Pending

end
end Gacs.Paper.Frontier
