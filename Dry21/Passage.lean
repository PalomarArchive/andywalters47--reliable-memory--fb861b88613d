module

public import Dry21.Pair
public import Gacs.Paper.Frontier.WorkBandRise
public import Gacs.Paper.Gap15.ClockDoomDecision

/-! §20.2. A first late reading between consecutive captures gives
the program its full stretch. A unanimous retirement cannot precede
the second settled observation on this linked interval. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1100000

variable {s : Level} {a b t u v w : Time} {o x y : ℤ} {n k m l : ℕ}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)

open Gap15 WorkBand

set_option exponentiation.threshold 6000 in
theorem DryPair.passage {j : Stage p e} (pair : j.DryPair o a v u w)
    (room : Lift21.wideEnough ≤ j.s.plan.R) (f : funded j.s) :
    ∃ lo hi, u < hi ∧ hi < w ∧ j.clearBand o lo w ∧
      lo+(lead j.s:Time)*j.s.high ≤ hi ∧
      Stretch j o lo hi (j.s.Q/2) ∧ ¬Doom.agreed j o hi := by
  obtain ⟨z,uz,zw,_,_,_,high⟩ := another_capture j.gridline pair.first pair.second
    pair.order (fun t d => pair.link t ⟨d.1,d.2.trans pair.strict.le⟩)
  have start : a+3*j.s.high ≤ u := by
    simpa only [clockDate,Nat.cast_ofNat] using
      (clockDate_mono j.s a (by decide : 3 ≤ 56000010)).trans pair.early
  obtain ⟨d,eq⟩ := exists_add_of_le start
  let lo := a+j.s.high+d
  have date : lo+2*j.s.high = u := by
    unfold lo
    rw [eq]
    ring
  have prior : lo ≤ u := le_self_add.trans date.le
  have clear : j.clearBand o lo w :=
    fun y h t l r => pair.dry y h t ((le_self_add.trans le_self_add).trans_lt l)
      (r.trans (add_le_add_left pair.strict.le _))
  have small (t : Time) (l : lo ≤ t) (r : t ≤ u) :=
    pair.first.2.1 t r (date.ge.trans (add_le_add_left l _))
  have space := split_room _ room
  have q := (stages j.s).1
  have early (t : Time) (l : lo ≤ t) (r : t ≤ u) : j.openAge o (j.s.Q/2) t := by
    have bound := (small t l r).2
    change 4*(stateRow j.r j.h o t (j.s.Q/2)).age.val ≤ 3*j.s.Q at bound
    unfold openAge
    unfold newRange at space
    omega
  have late : ¬j.belowAt o (j.s.Q/2) z := by
    change 4*j.s.U ≤ 4*(stateRow j.r j.h o z (j.s.Q/2)).age.val + 3*j.s.Q at high
    unfold belowAt
    omega
  obtain ⟨hi,l,h,stop,before⟩ := j.find_high (early _ le_rfl prior)
    (b:=z) ⟨z,⟨prior.trans uz.le,le_rfl⟩,late⟩
  have next : u < hi := lt_of_not_ge fun r => stop (early hi l.le r).early
  have endAt := h.trans_lt zw
  have run : j.BodyStrip o lo hi (j.s.Q/2) := by
    apply j.body_warm_gate f (u:=a) _ le_self_add l.le
    · exact ⟨by omega,by omega,fun t ht cold =>
        (small t ht.1 (cold.le.trans date.le)).1,before⟩
    exact fun y g t l r => pair.dry y g t l
      (r.trans (add_le_add_left (endAt.le.trans pair.strict.le) _))
  have one : lo+j.s.high ≤ u := by
    apply le_trans _ date.le
    rw [two_mul]
    exact add_le_add_right le_self_add _
  have time := one.trans next.le
  have paid := run.reached time (early _ le_self_add one) stop
  have size : 400000000 ≤ j.s.plan.R := le_trans (by decide) room
  refine ⟨lo,hi,next,endAt,clear,paid,
    ⟨run.localize,size,(small lo le_rfl prior).2.opening,time,stop⟩,?_⟩
  intro retirement
  apply Doom.settled_exit o run.localize room _ paid (j.outer_rim clear) stop
    retirement ⟨endAt.le,pair.second.2.1⟩
  intro t ht
  obtain ⟨r,_,tr,near,stamp⟩ := pair.link t
    ⟨next.le.trans ht.1,ht.2.trans pair.strict.le⟩
  exact ⟨r,tr,near,stamp⟩

end Stage
end
end Gacs.Paper.Frontier

