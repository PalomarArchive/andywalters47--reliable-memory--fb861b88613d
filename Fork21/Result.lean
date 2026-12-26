module

public import Loss21.Result
public import Fork21.Margins
public import Fork21.Suffix

/-! The full damage fork on the current New. The joint residual still
owes the original impression, with the new implication available. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen
open Stage WorkBand WorkBand.Cycle Damage
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 6000

variable {g : Goal} {j : MachineStage g} {c r : Time} {e : j.New}

theorem LastStamp.damage (init : j.startBirth) (later : SpentAfter j e.x e.v)
    (last : LastStamp j e.x c e.v) (cr : c ≤ r) (gap : GapDates j e.x r e.v) :
    RetirementHit j e.x c r e.v ∨ TerminalSuffix j e.x r e.v := by
  by_cases clean : j.clearBand e.x (r+halfRead j.s+32*j.s.high) e.v
  case neg =>
    unfold Stage.clearBand at clean
    push Not at clean
    obtain ⟨X,on,h,lo,hi,bad⟩ := clean
    have late : r+halfRead j.s+29*j.s.high < h := by
      rw [show r+halfRead j.s+32*j.s.high =
        r+halfRead j.s+29*j.s.high+3*j.s.high by ring] at lo
      exact lt_of_add_lt_add_right lo
    have past : c < h+8*j.s.high :=
      ((cr.trans (le_self_add.trans le_self_add)).trans_lt late).trans_le le_self_add
    have cluster := cluster_of last (show Hit j e.x c e.v X h from ⟨on,past,hi,bad⟩)
    exact .inl (cluster.struck init last cr gap late)
  obtain ⟨X,h,cluster⟩ := cluster_exists last
  have early : h ≤ r+halfRead j.s+29*j.s.high := by
    rcases cluster.anchor with eq|hit
    · exact eq.le.trans (cr.trans (le_self_add.trans le_self_add))
    by_contra! late
    have low := add_lt_add_left late (3*j.s.high)
    rw [show r+halfRead j.s+29*j.s.high+3*j.s.high =
      r+halfRead j.s+32*j.s.high by ring] at low
    exact clean X hit.1 h low hit.2.2.1 hit.2.2.2
  rcases cluster.choose init last cr gap early with retire|⟨z,cz,zr,before,near,row⟩
  · exact .inl retire
  have old := (cluster.old_enough init last).le.trans cz
  rw [show 4*j.s.high = 2*j.s.high+2*j.s.high by ring] at old
  obtain ⟨l,eq⟩ := exists_add_of_le (le_add_self.trans old)
  rw [add_comm] at eq
  have floor := le_of_add_le_add_right (old.trans eq.le)
  have now := e.cap.1.2.2
  exact .inr (suffix gap now clean cluster.dry later (cluster.columns eq.symm cz)
    floor eq.symm before near zr row)

theorem damage_fork : DamageGoal := by
  intro g j init _ e _ _ _ _ spent _ _ _ c last _ r cr gap
  exact LastStamp.damage init spent last cr gap

theorem restore_loss : ForkRest → LossRest := by
  intro rest g j init seen e ord old renewed fresh spent noEarly dry window
  exact rest g j init seen e ord old renewed fresh spent noEarly dry window
    (damage_fork g j init seen e ord old renewed fresh spent noEarly dry window)

theorem fork_result : ForkGoal := ⟨damage_fork,restore_loss⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
