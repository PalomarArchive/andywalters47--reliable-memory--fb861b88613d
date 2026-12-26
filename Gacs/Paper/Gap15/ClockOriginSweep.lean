module

public import Gacs.Paper.Gap15.ClockOriginSeed

/-! G · §19.5 → §20.2. A clear sweep beginning at the retained capture reaches the end of the observation or stops just before a real terminal decision. -/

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


def runTo (w t : Time) :=
  w ≤ t ∧ e.interval (seedAt j.s w) t (j.s.Q/2)

def atDecision (w t : Time) :=
  e.runTo w t ∧
  seedAt j.s w+(lead j.s:Time)*j.s.high ≤ t ∧ ¬j.belowAt e.y (j.s.Q/2) t

theorem sweep (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (stamp : captures j.r j.h e.y w) (cost : 3*j.s.high ≤ w)
    (hi : w ≤ b) (dry : j.clearBand e.y (leadIn j.s w) b) :
    e.runTo w b ∨ ∃ t ≤ b, e.atDecision w t := by
  let a := seedAt j.s w
  have seed := e.from_capture (room_of_width _ room) stamp cost hi
  by_cases cold : j.warmBefore e.y a b (j.s.Q/2)
  · exact .inl ⟨hi,⟨leadIn j.s w,le_rfl,dry⟩,seed.date,cold⟩
  obtain ⟨t,after,cut,ok,bad⟩ := e.strong_start seed cold
  have dry' : j.clearBand e.y (leadIn j.s w) t :=
    fun z m v l h => dry z m v l (h.trans (add_le_add_left cut _))
  have fit : e.interval a t (j.s.Q/2) :=
    ⟨⟨leadIn j.s w,le_rfl,dry'⟩,after.le,ok⟩
  have strip := e.body f fit
  have long := strip.reached after.le (seed.2.2.2.2 _ ⟨le_self_add,le_rfl⟩) bad
  have late := (seed_date cost).ge.trans (boundary_late j.s a).le
  exact .inr ⟨t,cut,⟨late.trans long,fit⟩,long,bad⟩

theorem runTo.pay {e : j.Pending} (r : e.runTo w t) (early : e.roomAt w)
    (debt : e.unresolved) (cost : 3*j.s.high ≤ w) :
    t+(bridgeLimit j.s:Time)*j.s.high < e.v := by
  have before : seedAt j.s w ≤ w := le_self_add.trans_eq (seed_date cost)
  exact lt_of_not_ge (fun due => debt.2.1 ⟨_,_,_,before.trans (le_self_add.trans early),due,r.2⟩)

end Stage.Pending

end
end Gacs.Paper.Frontier
