module

public import Gacs.Paper.Gap15.ClockSurplus
public import Gacs.Paper.Gap15.ClockFinal

/-! G · §16.4 → §20.2. One warm run pays the whole wait if its two ends are near enough to the observed interval. No route choice or exceptions are supplied by the history. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)

variable {i : ℕ}

/-- The strip is specified by two initial dwells of members
and one early interior clock. The entire observation band is
clear beginning one dwell before the start. -/
def interval (a b : Time) (i : ℕ) :=
  (∃ w, w+j.s.high ≤ a ∧ j.clearBand e.y w b) ∧ a+j.s.high ≤ b ∧ j.warmBefore e.y a b i

def single :=
  ∃ a b i, a ≤ e.u+(bridgeLimit j.s:Time)*j.s.high ∧
    e.v ≤ b+(bridgeLimit j.s:Time)*j.s.high ∧ e.interval a b i

theorem body (f : Gap15.funded j.s) (piece : e.interval a b i) :
    j.BodyStrip e.y a b i := by
  obtain ⟨⟨w,l,h⟩,date,init⟩ := piece
  exact j.body_warm_gate f h l (le_self_add.trans date) init

theorem single_bound (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (h : e.single) : e.v+6*j.s.high < e.u+j.s.next.high := by
  obtain ⟨a,b,k,time,last,piece⟩ := h
  have r := e.body f piece
  have on := Nat.lt_of_succ_lt r.inside.2
  have now := (r.before_cut on piece.2.1 le_rfl).1
  have bill := fits_join j.s room
  apply j.tail_bound room (r.approach_end on time piece.2.1) (by omega) _
    (j.inside_radius now).le last
  unfold age
  rw [zero_mul,add_zero]
  exact (Fin.isLt _).le.trans le_self_add


end Stage.Pending

end
end Gacs.Paper.Frontier
