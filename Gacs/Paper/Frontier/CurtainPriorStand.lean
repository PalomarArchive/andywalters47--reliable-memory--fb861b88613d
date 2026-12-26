module

public import Gacs.Paper.Frontier.CurtainStand
public import Gacs.Paper.Frontier.CurtainSettling

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
variable {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow}
    {k i l r : ℕ} {s : Level} {t v a b u w : Time}


/-- For a damaged date, start the protected cone at the two
settled dwells or the two dwells ending twenty before the strike. -/
theorem priorStand (z : Ascent e i t) (room : 400000000 ≤ j.s.plan.R)
    (mid : Stage.inside j.s k radius) (safe : j.cleanStrip e.y k radius e.u e.v)
    (cap : captures j.r j.h e.y e.u) (date : v ∈ Set.Icc e.u t) :
    j.Strip e.y k Twelve.reach v ∧ (v < t → heightAt j e.y k v < j.s.U-1) := by
  by_cases row : members j.r j.h e.y v
  · refine ⟨whole_strip (mid.smaller (by decide)) row,?_⟩
    intro vt
    exact (Nat.le_add_right _ _).trans_lt (slack z ⟨date.1,vt⟩ row
      (Nat.lt_of_succ_lt (mid.smaller (by decide : 0 ≤ radius)).2))
  obtain ⟨w,hit,up,lo⟩ := (z.measured v date).2.2 row
  obtain ⟨c,d,land,dv⟩ := e.patch_start (Gap15.affordable room) z.core (e.opening_of_capture cap)
    ⟨date.1,date.2.trans z.date.2⟩
    (fun l h => (z.young l ⟨h.1,h.2.trans_le date.2⟩).below) hit up
  have cd := land.near
  have strict : d < v := dv.lt_of_ne fun eq => row (eq ▸ (land.base d
    ⟨le_self_add.trans cd.le,le_rfl⟩).1.plain)
  have short : v ≤ d+62000000*j.s.high := by
    have q := land.room
    simp only [← NNReal.coe_le_coe,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat] at q lo ⊢
    linarith only [q,lo,NNReal.coe_nonneg j.s.high]
  obtain ⟨a,ea⟩ := e.window_start (e.opening_of_capture cap)
  have ac : a ≤ c := le_of_add_le_add_right (ea.le.trans (land.starts.trans cd.ge))
  have uv := z.date.1.trans z.date.2
  have all := settling cap ea uv mid safe
  have start : ∀ y ∈ Set.Icc c d, members j.r j.h e.y y ∧
      ∀ p, Stage.around k radius p →
        (stateRow j.r j.h e.y y p).age.val + radius < j.s.U-1 := by
    intro y hy
    have full := (land.base y hy).1.plain
    refine ⟨full,?_⟩
    intro p near
    have on := Nat.lt_of_succ_lt (Stage.around.inner mid near).2
    rcases le_total e.u y with back|front
    · exact slack z ⟨back,hy.2.trans_lt (strict.trans_le date.2)⟩ full on
    have bound := (cap.2.1 y front (ea.ge.trans (add_le_add_left (ac.trans hy.1) _))).2
    have pitch := pitch_distance (s:=j.s) (n:=j.s.Q) full.2.1
      (by omega : j.s.Q/2 < j.s.Q) p on (by omega) (by omega)
    have high := compute j.s room
    have huge := z.core.size
    have stage := (stages j.s).2
    change 4*(stateRow j.r j.h e.y y (j.s.Q/2)).age.val ≤ 3*j.s.Q at bound
    unfold radius Twelve.reach delta
    omega
  have keep := Stage.reserve_cone (m:=Twelve.reach) (n:=1000000000) (Gap15.affordable room)
    mid cd.le start (all.sub le_rfl ac (date.2.trans z.date.2)) dv
    (short.trans (add_le_add le_rfl (Stage.cone_price j.s)))
  obtain ⟨strip,early⟩ := keep v ⟨(le_self_add.trans cd.le).trans dv,le_rfl⟩
  have front := early k ⟨le_self_add,le_self_add⟩
  exact ⟨strip,fun _ => (Nat.le_add_right _ _).trans_lt front⟩

#print axioms priorStand
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain

