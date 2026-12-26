module

public import Bind22.WallPurge
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! The charge for the losses of a band that reaches an end of the row, from `Front.Ties` and `Front.EndCauses`. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w x z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s} {dir side : Bool}

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v)) (Td : T ≤ dusk55 j v)
  (clean : j.Swept e.y r (eve_w j v) T)
  (calm : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ T → ∀ h : e.Refill v k a t w, h.unforged)
  (gd : dawn j v+j.s.high ≤ g)
  (old : ∀ k t w, r.L ≤ k → k < r.R → g < w → w ≤ T → e.original v k w →
    PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w → ¬e.centreOrder k t)
  (lends : j.Lends) (gs : g+133*j.s.high ≤ s) (ET : E+40*j.s.high ≤ T)
include q f init big clear seen Td clean calm gd old lends gs ET

/-- The charge for the losses of a band that reaches the right end of the row. -/
theorem Urgent.wall_toll_right (hR : r.R = j.s.Q) (LR : r.L < r.R) (size : r.R ≤ r.L+42)
    (ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w)
    (causes : Front.EndCauses (r.R:ℤ) (j.s.high:ℝ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w (e.CentreLost r v T g) e.Heft) :
    ∃ Z : ℝ, ∀ {n t w}, e.CentreLost r v T g n t w → w+18000*j.s.high ≤ E →
      (∀ u, (s:ℝ) ≤ u → u < w → e.WMem_w n u) ∨
      (∃ m t' w', e.CentreLost r v T g m t' w' ∧ Front.Paid (s:ℝ) e.WMem_w e.Heft m w' ∧ w' ≤ w+11300*j.s.high ∧
        w ≤ w'+22900*j.s.high) ∨
      (w ≤ Z+29000*j.s.high ∧ Z ≤ w+22700*j.s.high) := by
  have gs' : g ≤ s := le_self_add.trans gs
  have ET' : E ≤ T := le_self_add.trans ET
  obtain ⟨Ev,W⟩ := q.wall_world_w f init big clear seen Td clean calm gd old
  exact Front.wall_end_toll W (q.wall_slow_w f init big clear seen Td clean gd gs') ties
    (q.wall_frame_w f init big clear seen Td clean calm gd old lends gs ET)
    (q.wall_frame_flip_w f init big clear seen Td clean calm gd old lends gs ET) causes
    (q.wall_at_w f init big clear seen Td clean calm gd old lends gs ET hR) (by exact_mod_cast LR)
    (by exact_mod_cast size) (by exact_mod_cast gs') (by exact_mod_cast ET')

/-- The charge for the losses of a band that reaches the left end of the row, in mirrored coordinates. -/
theorem Urgent.wall_toll_left (hL : r.L = 0) (LR : r.L < r.R) (size : r.R ≤ r.L+42)
    (ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w)
    (causes : Front.EndCauses (1-(r.L:ℤ)) (j.s.high:ℝ) (s:ℝ) (E:ℝ) (fun m => e.WMem_w (-m)) (fun m => e.WTie_w (1-m))
      (fun y => e.CentreLost r v T g (-y)) (fun m => e.Heft (-m))) :
    ∃ Z : ℝ, ∀ {n t w}, e.CentreLost r v T g (-n) t w → w+18000*j.s.high ≤ E →
      (∀ u, (s:ℝ) ≤ u → u < w → e.WMem_w (-n) u) ∨
      (∃ m t' w', e.CentreLost r v T g (-m) t' w' ∧ Front.Paid (s:ℝ) (fun m => e.WMem_w (-m)) (fun m => e.Heft (-m)) m w' ∧
        w' ≤ w+11300*j.s.high ∧ w ≤ w'+22900*j.s.high) ∨
      (w ≤ Z+29000*j.s.high ∧ Z ≤ w+22700*j.s.high) := by
  have gs' : g ≤ s := le_self_add.trans gs
  have ET' : E ≤ T := le_self_add.trans ET
  obtain ⟨Ev,W⟩ := q.wall_world_w f init big clear seen Td clean calm gd old
  have F := q.wall_frame_w f init big clear seen Td clean calm gd old lends gs ET
  have F' : Front.Frame (1-(1-(r.L:ℤ))) (1-(1-(r.R:ℤ))) (j.s.high:ℝ) (s:ℝ) (E:ℝ) (fun m => e.WMem_w (- -m))
      (fun m => e.WTie_w (1-(1-m))) (fun y => e.CentreLost r v T g (- -y)) (fun m => e.Heft (- -m))
      (fun m => e.WBorn_w r s E false (- -m)) (fun m => e.WBorn_w r s E true (- -m)) := by
    simpa only [sub_sub_cancel,neg_neg] using F
  exact Front.wall_end_toll W.flip (q.wall_slow_w f init big clear seen Td clean gd gs').flip ties.flip
    (q.wall_frame_flip_w f init big clear seen Td clean calm gd old lends gs ET) F' causes
    (q.wall_at_flip_w f init big clear seen Td clean calm gd old lends gs ET hL) (by omega)
    (by omega) (by exact_mod_cast gs') (by exact_mod_cast ET')
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
