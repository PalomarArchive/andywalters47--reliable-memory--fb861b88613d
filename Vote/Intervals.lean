module

public import Vote.Goal
public import Gacs.Paper.Frontier.ChargePrepare
public import Gacs.Paper.Frontier.CurtainPitch

/-! CLAUDE_1, 22 December 2026. The lab's ChargeIntervals for a general recovery window. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Stage Stage.Ballot Stage.Pending Shelter
open Live Live.Access Live.Parity Live.Parity.Height
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 1800000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
  {e : j.RecoveryWindow} {s : Level} {k r : Fin 3}


open Template Live.Desk
open Banks.Patch
variable (h : Plan e)

theorem funded (j : Stage (Assembly.receiver.design g) g.val) : 400000000 ≤ j.s.plan.R :=
  (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)

theorem length (r : Fin 3) : h.ca r + 2*j.s.high ≤ h.cb r := by
  have wide : beginRound j.s r + 124000002 < endRound j.s r := by
    have := h.above.core.size
    unfold beginRound endRound
    have pay := Banks.size j.s (funded j)
    unfold Eval.unit at pay ⊢
    omega
  have d := Gate.distant h.above (h.compute r).left (h.compute r).right wide
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 62000000) zero_le) _) d.le

theorem roundZone (dry : ¬risk e (h.ca r) (h.cb r)) :
    Working j e.y (h.ca r) (h.cb r) h.pivot r := by
  let y := e
  have z := h.above
  have p := h.compute r
  have strip := (Gate.sound z (funded j) p.left p.right p.order dry).1
  have pos : h.pivot < j.s.Q := Nat.lt_of_succ_lt z.core.inner.2
  have pay := Banks.size j.s (funded j)
  have big := z.core.size
  have time : h.ca r + j.s.high ≤ h.cb r :=
    le_trans (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 2)) _) (length h r)
  refine ⟨Six.deck strip (funded j) time ?_,?_⟩
  · intro i on
    have bound : heightAt j y.y i (h.ca r) ≤ heightAt j y.y h.pivot (h.ca r) + j.s.Q :=
      pitch_distance (s:=j.s) (n:=j.s.Q) (strip.rows _ ⟨le_rfl,p.order.le⟩).2.1 pos i on
        (by omega) (by omega)
    rw [p.left.age] at bound
    change heightAt j y.y i (h.ca r) + 7000 < Banks.openAt j.s r
    unfold beginRound at bound
    unfold Banks.openAt
    omega
  intro i on
  have bound : heightAt j y.y h.pivot (h.cb r) ≤ heightAt j y.y i (h.cb r) + j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q) (strip.rows _ ⟨p.order.le,le_rfl⟩).2.1 on h.pivot pos
      (by omega) (by omega)
  rw [p.right.age] at bound
  change Banks.openAt j.s r + 2 * Pulse.fee j.s < heightAt j y.y i (h.cb r)
  unfold endRound at bound
  unfold Banks.openAt Eval.unit
  unfold Eval.unit at pay
  omega

theorem lateZone (dry : liveBank h k) :
    Zone j e.y (h.pa k) (h.pb k) h.pivot (Six.active j.s k) (Six.untilEnd j.s k) := by
  have d := (h.paid k dry).1
  refine ⟨d,?_⟩
  intro i on
  have pos : h.pivot < j.s.Q := Nat.lt_of_succ_lt h.above.core.inner.2
  let y := e
  have p := h.process k
  have bound : heightAt j y.y h.pivot (h.pb k) ≤ heightAt j y.y i (h.pb k) + j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q) (d.strip.rows _ ⟨p.order.le,le_rfl⟩).2.1 on h.pivot pos
      (by omega) (by omega)
  rw [p.exit.age] at bound
  unfold Six.stop at bound
  change Six.untilEnd j.s k < heightAt j y.y i (h.pb k)
  omega


end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any
