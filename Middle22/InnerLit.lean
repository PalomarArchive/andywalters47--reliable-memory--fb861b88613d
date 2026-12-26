module

public import Middle22.Pin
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

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false

/-- On the selected interior bay, one still slot already recovers two whole dwells.
The extra margins locate this bay within one of each scar extreme.
No end correction, clock input or assumption about any second bay. -/
theorem inner_lit (g : Goal) (j : Stage (Assembly.receiver.design g) g.val)
    (init : j.startBirth) (e : j.RecoveryWindow) (req : need e)
    {i v a b r} (rem : e.Remaining i v a b r) {r' : Rims j.s} (bay : e.Bay r')
    (gap : r'.L < r'.R)
    (first : ∃ k < j.s.Q, e.scar k ∧ k ≤ r'.L+1)
    (last₀ : ∃ k < j.s.Q, e.scar k ∧ r'.R ≤ k+2)
    {n : ℕ} (one : 1 ≤ n) (idx : n < 1000) (still : e.Still r' a v n) : e.lit v := by
  have paid := Stage.paid (Assembly.receiver.room g) j
  have q := rem.toUrgent
  have large := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  by_cases tip : nearTipL e
  swap
  · have l : 130 ≤ r'.L := by
      by_contra! o
      obtain ⟨k,on,hit,near⟩ := first
      exact tip ⟨k,on,hit,.inl (by omega)⟩
    have h : r'.R+130 ≤ j.s.Q := by
      by_contra! o
      obtain ⟨k,on,hit,near⟩ := last₀
      exact tip ⟨k,on,hit,.inr (by omega)⟩
    have lane : e.Lane r' := ⟨by omega,by omega,bay.cover⟩
    exact lit_of_calm init req rem tip lane l h (by omega : n < 1100)
      (still.calm q paid init large lane one (by omega))
  by_contra dark
  have held := near_calm_held q paid init large bay.shoal idx
    (still.near_calm q paid init large bay.shoal one (by omega))
  have cover := bay.shoal.clear
  have len : 1 ≤ r'.length := by unfold Rims.length; omega
  have l := bay.l
  have h := bay.h
  obtain ⟨start,last⟩ := near_dates (j:=j) (r:=r') v idx
  rcases held.joined_or_seam q paid cover len (le_self_add.trans start) last with joined|⟨k,lo,hi,kl,kr,cut,row⟩
  · exact dark (held.lit_of_joined q paid cover start last (by omega) joined)
  obtain ⟨t,ht,meet⟩ := clear_seam (near_clocks_of_gaps at_very_end) g j init e req rem tip dark
    r' cover (by omega) (by omega) n idx held k lo hi kl kr row
  exact cut t ht meet
end
end Gacs.Paper.Frontier.GTargets
