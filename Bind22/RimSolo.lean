module

public import Cut22.Result
public import Mine.TwoClear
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

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15 Chain
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {i k : ℕ}
  {v a b s : Time} {r : Rims j.s}

set_option maxHeartbeats 1100000 in
/-- A lone open link over this shorter sample must join if the two exterior
pairs held. The hypothesis on them is membership only, with no clock assumption. -/
theorem Urgent.rim_solo (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (cover : e.nearClear r)
    (wide : r.L+1 ≤ r.R) (l : 2 ≤ r.L) (hr : r.R+2 ≤ j.s.Q)
    (lo : 21 ≤ k) (hi : k+23 ≤ j.s.Q) (kl : r.L ≤ k+1) (kr : k < r.R)
    (as : a ≤ s) (early : v+23*j.s.high ≤ s) (last : s+3590*j.s.high ≤ v+60000000*j.s.high)
    (held : e.heldFlanks r a (s+3590*j.s.high))
    (life : ∀ n < j.s.Q, MemberRun j.A (Seventeen.baseAt j.A e.y n) s (s+3590*j.s.high))
    (pos : ∀ w ∈ Set.Icc s (s+3590*j.s.high), ∀ n < j.s.Q, (Seventeen.row j.A e.y w n).addr.val = (n:ℤ))
    (row : ∀ w ∈ Set.Icc s (s+3590*j.s.high), ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y w m) :
    ∃ t ∈ Set.Icc s (s+3590*j.s.high), joint j.A e.y t k := by
  have seen := GTargets.two_age_of_hold q f init big cover ⟨wide,l,hr⟩ last held
  by_contra! cut
  have solo : Alone j e.y k s (s+3590*j.s.high) :=
    ⟨lo,hi,life,pos,row,cut,fun w hw =>
      q.near_seam_hue cover seen (by omega) (by omega) (by omega)
        ⟨as.trans hw.1,hw.2⟩ (last.trans q.room.le) (row w hw)⟩
  have width := r.middle (by omega) (by omega)
  unfold delta at width
  have late := q.late_start f init big
  have size := Stage.settled_width j big
  have gap (t) (ht : t ∈ Set.Icc s (s+3590*j.s.high)) :
      |axis (plate j e.y t (k-armLen j k true))-axis (plate j e.y t (k+1+armLen j k false))| ≤
        ((armLen j k true+armLen j k false+1:ℕ):ℤ) := by
    have reachL : armLen j k true = min 62 k := rfl
    have reachR : armLen j k false = min 62 (j.s.Q-2-k) := rfl
    refine (q.near_gap f cover wide l hr size late (ht.2.trans last)
      (fun m o w y => seen m o w ⟨y.1,y.2.trans ht.2⟩) (early.trans ht.1)
      (by omega) (by omega) (by omega)).trans ?_
    omega
  have first := gap s ⟨le_rfl,le_self_add⟩
  have mid := gap (s+3076*j.s.high)
    ⟨le_self_add,add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _⟩
  have start₀ : v+22*j.s.high ≤ s :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans early
  by_cases lips : 28 < (plate j e.y s (r.L-1)).age.on ∧ 28 < (plate j e.y s r.R).age.on
  · have young := q.near_young_of_lips cover l hr kl kr solo as last seen lips.1 lips.2
    refine q.no_near_clock cover l hr kl kr solo as last seen ⟨young,?_,mid⟩
    intro w hw c _
    have on : (if c then 0 else j.s.Q-1 : ℕ) < j.s.Q := by split <;> omega
    exact q.quiet_end f c ⟨start₀.trans hw.1,hw.2.trans last⟩ ((life _ on).live w hw) (pos w hw _ on)
  exact q.near_no_young_lip endDuel f cover l hr kl kr solo as start₀ last seen
    (by omega) first mid
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
