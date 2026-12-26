module

public import Race.Base
public import Gacs.Paper.Time19.GrowthGoal
public import Gacs.Paper.Time19.Duel

/-! §21.12. The camp: the middle of 78 colonies on one side of the target, all of one color at the start. The hole of the start fills
at most a third of a colony, so one of the two sides is clean. Which one is seen from the past (`seenStation`). -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section
namespace Pressure

section color
variable {p : Design} {δ : ℝ} {J : Stage p δ} {x : ℤ} {r : Bool} {s : Strong.Word 1}

theorem lit.correct (setup : LocalInput J.trial p.orbit J.n x J.w)
    (ready : lit p J.n J.w (baseSite p.plan J.n x r) s) : s = J.trial.msg := by
  let c := baseSite p.plan J.n x r
  let W := big p.plan J.n
  let B₀ : ℤ := B p.plan.R J.n
  have paid : 23*B₀ ≤ W := by
    change 23*(B p.plan.R J.n:ℤ) ≤ (B p.plan.R (J.n+1):ℤ)
    exact_mod_cast (show 23*B p.plan.R J.n ≤ B p.plan.R (J.n+1) from
      (Eleven.step p.plan.large J.n).bigW)
  have pos : 0 < B₀ := by unfold B₀; exact_mod_cast (scales_pos p.plan.large J.n).1
  obtain ⟨lo,hi,_,_,narrow,row⟩ := setup.initial
  change 3*(hi-lo) < W at narrow
  obtain ⟨y,place,out⟩ : ∃ y : ℤ, |y-c| ≤ W ∧ (y+B₀ ≤ lo ∨ hi ≤ y) := by
    by_cases left : c-W+B₀ ≤ lo
    · exact ⟨c-W,abs_le.mpr (by omega),.inl left⟩
    exact ⟨c+W,abs_le.mpr (by omega),.inr (by omega)⟩
  have dist := abs_le.mp place
  have l : x-40*W ≤ c ∧ c ≤ x+40*W := by
    unfold c baseSite
    change x-40*W ≤ (if r then x-39*W else x+40*W) ∧
      (if r then x-39*W else x+40*W) ≤ x+40*W
    split <;> omega
  have actual := row y (by
    change x - Lift21.guard*W ≤ y
    norm_num [Lift21.guard,C₂,Twelve.span₀];omega) (by
    change y+B₀ ≤ x+(Lift21.guard+2:ℤ)*W
    norm_num [Lift21.guard,C₂,Twelve.span₀];omega) out
  have observed := ready y (show |y-c| ≤ 39*W by omega)
  obtain ⟨z,t,d,close,near,seen⟩ := observed.1.2.1
  exact (observed.1.2.2 z t d close near seen).symm.trans (actual.1.2.2 z t d close near seen)

theorem litStation (J : Stage p δ) (x : ℤ) (setup : LocalInput J.trial p.orbit J.n x J.w) :
    lit p J.n J.w (station p J.n x J.w) J.trial.msg := by
  unfold station
  by_cases west : ∃ s, lit p J.n J.w (baseSite p.plan J.n x true) s
  · rw [decide_eq_true west]
    obtain ⟨s,ready⟩ := west
    rw [←ready.correct setup]
    exact ready
  rw [decide_eq_false west]
  let W := big p.plan J.n
  let B₀ : ℤ := B p.plan.R J.n
  have paid : 23*B₀ ≤ W := by
    change 23*(B p.plan.R J.n:ℤ) ≤ (B p.plan.R (J.n+1):ℤ)
    exact_mod_cast (show 23*B p.plan.R J.n ≤ B p.plan.R (J.n+1) from
      (Eleven.step p.plan.large J.n).bigW)
  obtain ⟨lo,hi,_,_,narrow,row⟩ := setup.initial
  change 3*(hi-lo) < W at narrow
  have step : ∀ y : ℤ, x-78*W ≤ y → y ≤ x+79*W → y+B₀ ≤ lo ∨ hi ≤ y →
      germBlue (shown p.orbit) J.w J.trial.msg J.n (SelfOrg.start p.plan J.n) y := by
    intro y first last outside
    exact row y (by
      change x-Lift21.guard*W ≤ y
      norm_num [Lift21.guard,C₂,Twelve.span₀];omega) (by
      change y+B₀ ≤ x+(Lift21.guard+2:ℤ)*W
      norm_num [Lift21.guard,C₂,Twelve.span₀];omega) outside
  by_cases left : x+B₀ ≤ lo
  · exfalso
    apply west
    refine ⟨J.trial.msg,?_⟩
    intro y close
    change |y-(x-39*W)| ≤ 39*W at close
    rw [abs_le] at close
    exact step y (by omega) (by omega) (.inl (by omega))
  intro y close
  change |y-(x+40*W)| ≤ 39*W at close
  rw [abs_le] at close
  exact step y (by omega) (by omega) (.inr (by omega))

end color

theorem stationLoc (p : Design) (n : ℕ) (x : ℤ) (w : Sample p.base) :
    |station p n x w - x| ≤ 40*big p.plan n := by
  have b : 0 < big p.plan n := by exact_mod_cast (scales_pos p.plan.large (n+1)).1
  unfold station baseSite
  rw [abs_le]
  split <;> omega


/-- The camp of a round, and the width of a colony. -/
abbrev camp {g : Goal} (e : Round g) := station (installed g) e.j.n e.x e.j.w
abbrev broad {g : Goal} (e : Round g) := big (installed g).plan e.j.n

theorem campOrigin {g : Goal} {e : Round g} {y : ℤ} (h : |y-camp e| ≤ 36*broad e) :
    originColor (shown (installed g).orbit) e.j.w e.j.n e.j.trial.msg y
      (SelfOrg.start (installed g).plan e.j.n) (3*big (installed g).plan e.j.n) := by
  intro z near
  apply (litStation e.j e.x e.waiting.1 z _).1
  change |y-station (installed g) e.j.n e.x e.j.w| ≤ 36*big (installed g).plan e.j.n at h
  rw [abs_le] at *
  omega

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.campOrigin
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.seenStation
