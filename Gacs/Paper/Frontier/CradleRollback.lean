module

public import Gacs.Paper.Frontier.CradlePivot

/-! Rewind independently at each address, then use physical Purge to compare the clocks at a common date. -/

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
open Nineteen

open Uniform.Live
variable {d : Bool}

theorem rollback : RollbackGoal := by
  intro p δ r o a t d funds area mark w old fin
  have margin : 12000*r.s.Q+15000000*r.s.Q ≤ lossJ r.s := by
    unfold lossJ budgetJ
    rw [show attribUnits=846302829 by decide]
    omega
  have prior : a+r.s.high < w := lt_of_le_of_lt
    (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 267)) _) old
  have bank (k : ℕ) (site : k < r.s.Q) : Watched r (pitch r o k) o a t := by
    obtain ⟨c,seen⟩ := area.site (l:=k) (by unfold innerAddr;omega)
    obtain ⟨m,base,_⟩ := mark k site
    have bound := (area k site).span
    exact ⟨Splice.rewind (r.table funds) r.orders c seen bound base m margin le_rfl le_rfl,c,seen,bound⟩
  constructor
  · intro k site
    obtain ⟨x,y,⟨h⟩⟩ := (bank k site).run w prior fin
    exact ⟨x,y,(flows (fixed r) h).trans (mark k site).2.2⟩
  intro i hi k hk
  exact diffuse (f:=fun q => posAge r (pitch r o q) w) (n:=r.s.Q)
    (fun q h => skew r funds h (bank q (by omega)) (bank _ h) old fin) i k hi hk

end
end Gacs.Paper.Frontier.Cradle.Splice

