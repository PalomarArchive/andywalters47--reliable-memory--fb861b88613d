module

public import Gacs.Paper.Frontier.CurtainSpace
public import Gacs.Paper.Frontier.CurtainWarm

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
variable {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow}
    {k i l r : ℕ} {s : Level} {t v a b u w : Time}

theorem slack (z : Ascent e i t) (date : v ∈ Set.Ico e.u t)
    (row : members j.r j.h e.y v) (on : k < j.s.Q) :
    (stateRow j.r j.h e.y v k).age.val + radius < j.s.U-1 := by
  have iq := Nat.lt_of_succ_lt z.core.inner.2
  have gap := pitch_distance (s:=j.s) (n:=j.s.Q) row.2.1 iq k on (by omega) (by omega)
  have young := z.young v date
  have huge := z.core.size
  unfold Stage.beforeEnd at young
  unfold radius Twelve.reach delta
  omega

/-- If the rest of the colony is missing, membership still follows
pointwise throughout the indicated protected cone. -/
theorem stand (z : Ascent e i t) (room : 400000000 ≤ j.s.plan.R)
    (mid : Stage.inside j.s k radius) (safe : j.cleanStrip e.y k radius e.u e.v)
    (ua : e.u ≤ a) (ab : a+2*j.s.high ≤ b)
    (dry : ¬risk e a b) (date : v ∈ Set.Icc a t) :
    j.Strip e.y k Twelve.reach v ∧ (v < t → heightAt j e.y k v < j.s.U-1) := by
  have uv := ua.trans date.1
  by_cases row : members j.r j.h e.y v
  · refine ⟨whole_strip (mid.smaller (by decide)) row,?_⟩
    intro vt
    exact (Nat.le_add_right _ _).trans_lt (slack z ⟨uv,vt⟩ row
      (Nat.lt_of_succ_lt (mid.smaller (by decide : 0 ≤ radius)).2))
  obtain ⟨c,d,ac,warm,dv,short,full⟩ := seed z ua ab dry date row
  have cd : c ≤ d := le_self_add.trans warm
  have strict : d < v := dv.lt_of_ne fun eq => row (eq ▸ full d ⟨cd,le_rfl⟩)
  have uc := ua.trans ac
  have every (y) (hy : y ∈ Set.Icc c d) := full y hy
  have start : ∀ y ∈ Set.Icc c d, members j.r j.h e.y y ∧
      ∀ p, Stage.around k radius p →
        (stateRow j.r j.h e.y y p).age.val + radius < j.s.U-1 := by
    intro y hy
    exact ⟨every y hy,fun _ near => slack z
      ⟨uc.trans hy.1,hy.2.trans_lt (strict.trans_le date.2)⟩ (every y hy)
        (Nat.lt_of_succ_lt (Stage.around.inner mid near).2)⟩
  have keep := Stage.reserve_cone (m:=Twelve.reach) (n:=1000000000) (Gap15.affordable room)
    mid warm start (safe.sub le_rfl uc (date.2.trans z.date.2)) dv
    (short.trans (add_le_add le_rfl (Stage.cone_price j.s)))
  obtain ⟨strip,early⟩ := keep v ⟨cd.trans dv,le_rfl⟩
  have front := early k ⟨le_self_add,le_self_add⟩
  exact ⟨strip,fun _ => (Nat.le_add_right _ _).trans_lt front⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain

