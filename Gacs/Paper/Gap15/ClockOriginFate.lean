module

public import Gacs.Paper.Gap15.ClockOriginSweep

/-! G · §19.5 → §20.2. Before the first injury the retained word cannot outlive a unanimous decision past the actual cut budget. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m : ℕ} {i j : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {w : Time}


theorem atDecision.delay {e : j.Pending} (g : e.atDecision w t)
    (cost : 3*j.s.high ≤ w) : w+j.s.high ≤ t := by
  have h : 3 ≤ lead j.s := by unfold lead;omega
  rw [←seed_date cost,add_assoc,show 2*j.s.high+j.s.high = 3*j.s.high by ring]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (show (3:Time) ≤ lead j.s by exact_mod_cast h) zero_le)).trans g.2.1

namespace Record
variable {e} (d : e.Record e.v w v)
include d

theorem price_at (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (stop : b ≤ e.v)
    (band : j.clearBand e.y a b) (row : e.interval a t k)
    (before : w+j.s.high ≤ t) (late : a+(lead j.s:Time)*j.s.high ≤ t) (high : ¬j.belowAt e.y k t) : Doom.pricedEnd j e.y t b ∨ Doom.dissent j e.y t := by
  rcases le_or_gt b (splitEnd j.s t) with h|h
  · exact .inl (.inl h)
  have strip := e.body f row
  by_cases dead : Doom.agreed j e.y t
  · have expire := Doom.expires_on e strip room
      (fun _ h => d.covered ((le_self_add.trans before).trans h.1) (h.2.trans stop)) late band high dead
    exact .inl (.inr ⟨dead,expire⟩)
  right
  apply Doom.divide _ dead
  by_contra none
  have alive : j.undoomed e.y t := fun i l =>
    Bool.eq_false_iff.mpr (fun m => none ⟨i,l,m⟩)
  have clear : j.clearBand e.y a (splitEnd j.s t) :=
    fun z m p l r => band z m p l (r.trans (add_le_add_left h.le _))
  obtain ⟨z,c,lt,turn,l,_,_,real⟩ := strip.physical_capture room late clear high alive
  have first := lt_of_add_lt_add_right ((before).trans_lt lt)
  exact d.no_new (first.trans turn) (l.trans (h.le.trans stop)) real

theorem cut_price (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (cost : 3*j.s.high ≤ w) (stop : b ≤ e.v)
    (dry : j.clearBand e.y (leadIn j.s w) b)
    (g : e.atDecision w t) : Doom.pricedEnd j e.y t b ∨ Doom.dissent j e.y t := by
  apply d.price_at f room stop _ g.1.2 (g.delay cost) g.2.1 g.2.2
  exact fun z m p l r => dry z m p (le_self_add.trans_lt l) r

end Record

end Stage.Pending

end
end Gacs.Paper.Frontier
