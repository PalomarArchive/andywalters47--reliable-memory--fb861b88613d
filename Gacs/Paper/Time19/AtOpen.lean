module

public import Gacs.Paper.Time19.StartGoal
public import Gacs.Paper.Time19.OpeningAge

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending WorkBand
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ}
  {lo hi t v w q r z a u : Time} {pivot : ℕ}

theorem openEnough : OpenEnough := by
  intro g j e h p
  have big := room_of_width j.s (Assembly.receiver.room g)
  have size := spare j.s big
  have bound := p.young
  refine ⟨p.strip,big,?_,?_,p.high⟩
  · refine Nineteen.opening_of_small ?_
    change heightAt j e.x (j.s.Q/2) (afterStorm e) ≤ j.s.Q
    omega
  have large : 1 ≤ lead j.s := by unfold lead;omega
  have pay : j.s.high ≤ (lead j.s:Time)*j.s.high := by
    exact le_mul_of_one_le_left zero_le (by exact_mod_cast large)
  exact (add_le_add le_rfl pay).trans p.paid

end
end Gacs.Paper.Frontier.Time19
