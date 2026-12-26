module

public import Gacs.Paper.Frontier.CradleHold

/-! Every earlier upper observation persists into the final clearance interval. The excluded set includes all earlier times, with no clock synchronization. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}
open SelfOrg Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ} {r : Stage p δ} {k : ℕ}

theorem upperStill (R : Rise p δ) (big : 2*SelfOrg.cost ≤ p.plan.R)
    (init : (level R).startBirth) (close : |y-R.x| ≤ 207*Lift21.big p.plan R.n)
    (early : byStart R b) : Still (level R) y b := by
  let w := Lift21.big p.plan R.n
  have pos : 0 < w := by unfold w Lift21.big; exact_mod_cast (scales_pos p.plan.large (R.n+1)).1
  change |y-R.x| ≤ 207*w at close
  refine ⟨Reach.paidGuard (j:=level R) (FirstHue.paid R (y:=y) (by change _ ≤ 5400*w;omega)
    early) y (by simp),?_⟩
  intro x l u edge now
  change |x-y| ≤ 2*w at l
  apply FirstHue.quiet R big init x _ u (edge.trans early) now
  apply (abs_sub_le x y R.x).trans
  change _ ≤ 2400*w
  omega

theorem clearance : ClearGoal := by
  intro p δ R o b r big init inside early birth
  have pos : 0 < r.M.B := (scales_pos p.plan.large r.n).1
  have stay (q s : Time) (qs : q ≤ s) (sb : s < b) (y : ℤ)
      (l : |y-o| < 3*(r.M.B:ℤ)) (seen : r.present y q) : r.present y s := by
    have close : |y-R.x| ≤ 207*Lift21.big p.plan R.n := by
      change |y-o| < 3*Lift21.big p.plan R.n at l
      refine (abs_sub_le y o R.x).trans ?_
      unfold FirstHue.inner at inside
      have pos' : 0 < Lift21.big p.plan R.n := by unfold Lift21.big; exact_mod_cast (scales_pos p.plan.large (R.n+1)).1
      omega
    exact (hold r big (upperStill R big init close (sb.le.trans early)) qs seen).1
  constructor
  · intro q lt seen
    obtain ⟨_,d,⟨a,l,h⟩,absent⟩ := birth
    obtain ⟨u,after,last⟩ := exists_between (max_lt lt l)
    have on := stay q u ((le_max_left _ _).trans after.le) last o (by simp;omega) seen
    have eq : r.h o u = d := h u ((le_max_right _ _).trans_lt after) last
    change r.M.L.present (r.h o u) at on
    exact absent (eq ▸ on)
  rintro ⟨a,l,isolated⟩ q lt y near seen
  obtain ⟨u,after,last⟩ := exists_between (max_lt lt l)
  have full := (le_max_right _ _).trans_lt after
  have on := stay q u ((le_max_left _ _).trans after.le) last y near seen
  have cut := isolated u full last y on
  rw [abs_lt] at near
  have point : max y (o-2*(r.M.B:ℤ)) ∈ Set.Ico (o-2*(r.M.B:ℤ)) (o+3*(r.M.B:ℤ)) :=
    ⟨by omega,by omega⟩
  exact Set.disjoint_left.mp cut point ⟨by omega,by omega⟩

end
end Gacs.Paper.Frontier.Cradle.Splice

