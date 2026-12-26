module

public import Short22.WallCause
public import Short22.WallSettle
public import Short22.ShortToll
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

/-! Apply the actual physical settlement to the entire opening. There is
no hypothesis about ties at the initial time, or a quiet terminal slot. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false
variable {p : Design} {d : ℝ} {j : Stage p d} {i k : ℕ} {c b v g s₀ s E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}

set_option maxHeartbeats 2500000 in
theorem Urgent.charge_brink
    (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (clear : e.nearClear r) (seen : e.planted r c (dusk j v)) (Td : T ≤ dusk j v)
    (clean : j.Swept e.y r (eve j v) T)
    (calm : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ T → ∀ h : e.Refill v k a t w, h.unforged)
    (gd : dawn j v+j.s.high ≤ g)
    (old : e.centreUnretired r v g T)
    (lends : j.Lends) (gs₀ : g+133*j.s.high ≤ s₀) (eq : s = s₀+25200*j.s.high)
    (ET : E+40*j.s.high ≤ T) (thin : r.R ≤ r.L+21)
    (edge : r.L = 0 ∨ r.R = j.s.Q)
    {n : ℤ} {t w : ℝ} (loss : e.CentreLost r v T g n t w)
    (late : (s:ℝ)+6200*j.s.high < w) (room : w+11431*j.s.high ≤ E) :
    ∃ m t' w', e.CentreLost r v T g m t' w' ∧ (s:ℝ) ≤ w' ∧
      (∀ u, (s:ℝ) ≤ u → u < w' → e.WMem m u) ∧
      w ≤ w'+6200*j.s.high ∧ w' ≤ w+11300*j.s.high := by
  have gs : g+133*j.s.high ≤ s := gs₀.trans (eq ▸ le_self_add)
  have gs' : g ≤ s := le_self_add.trans gs
  have ET' : E ≤ T := le_self_add.trans ET
  have top : (E:ℝ) ≤ T := by exact_mod_cast ET'
  have narrow : (r.R:ℤ) ≤ r.L+21 := by exact_mod_cast thin
  have size : 1000 ≤ j.s.Q := le_trans (by norm_num) (Stage.settled_width j big)
  obtain ⟨Ev,W⟩ := q.wall_world f init big clear seen Td clean calm gd old
  have settled := q.part_settled f init big clear seen Td clean calm gd old lends
    W (fun h => h) r.inside thin le_rfl gs₀ top ET
  have ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (s:ℝ) (E:ℝ) e.WMem e.WTie := by
    rw [eq]
    push_cast
    exact Front.Settled.ties W settled narrow (by exact_mod_cast (le_self_add.trans gs₀)) top
  have F := q.wall_frame f init big clear seen Td clean calm gd old lends gs ET
  have F' := q.wall_frame_flip f init big clear seen Td clean calm gd old lends gs ET
  have slow := q.wall_slow f init big clear seen Td clean gd gs'
  have low : (g:ℝ) ≤ s := by exact_mod_cast gs'
  rcases edge with left|right
  · have flip₂ : Front.Frame (1-(1-(r.L:ℤ))) (1-(1-(r.R:ℤ))) (j.s.high:ℝ) (s:ℝ) (E:ℝ)
        (fun m => e.WMem (- -m)) (fun m => e.WTie (1-(1-m)))
        (fun y => e.CentreLost r v T g (- -y)) (fun m => e.Heft (- -m))
        (fun m => e.WBorn r s E false (- -m)) (fun m => e.WBorn r s E true (- -m)) := by
      simpa only [sub_sub_cancel,neg_neg] using F
    have K := q.wall_at_flip f init big clear seen Td clean calm gd old lends gs ET left
    have neg : e.CentreLost r v T g (- -n) t w := by simpa using loss
    obtain ⟨m,u,o,paid⟩ := Front.short_toll W.flip slow.flip ties.flip F' flip₂ K
      (q.wall_causes_left f init big clear seen Td clean calm gd old lends gs left (by omega) ties)
      (by omega) low top (n:=-n) neg late room
    exact ⟨-m,u,o,paid⟩
  have K := q.wall_at f init big clear seen Td clean calm gd old lends gs ET right
  exact Front.short_toll W slow ties F F' K
      (q.wall_causes_right f init big clear seen Td clean calm gd old lends gs right (by omega) ties) narrow low top loss late room

end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
