module

public import Gacs.Paper.Uniform.LiveRecoverTapeGuard
public import Gacs.Paper.Uniform.LiveRecoverMend

/-! §§13.3,19.1. Validator scans over a shorter header still satisfy neighbor confinement over the full symbol panel. Outlying pitches need no fictitious neighbor. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Test
open Gacs.Strong (Word)
open Twelve Parity
variable {H s i j t a n u m b k r l : ℕ} {x : Parity.Trace}
set_option synthInstance.maxSize 1024

open Parity.Pulse
variable {M z src : ℕ}

theorem extendedPull (h : H ≤ M) (dir : Bool) :
    Pulse.safe M (fun i => write transit (pull H dir i)) := by
  intro i e
  apply Pulse.set (dst:=transit) (a:=pull H dir i) rfl (by unfold own transit;omega)
  cases dir <;> simp only [pull,Bool.false_eq_true,ite_false,ite_true]
  · split
    next g =>
      exact ⟨by unfold own carrier;omega,fun _ => g,show i-1<M by omega,
        other _ (by decide : carrier ≠ transit)⟩
    trivial
  split
  next g =>
    exact ⟨by unfold own carrier;omega,by simp,g.trans_le h,
      other _ (by decide : carrier ≠ transit)⟩
  trivial

theorem extendedScan (h : H ≤ M) (s : own src) (e : src ≠ carrier) (dir : Bool) (a : Choice) :
    Pulse.safe M (Parity.sweep H src dir a z) := by
  by_cases step : z ≠ 0 ∧ (z-1)%4 = 0
  · have eq : Parity.sweep H src dir a z = (fun j => write transit (pull H dir j)) := by
      funext j;simp only [Parity.sweep,ite_eq_right step.1,ite_eq_left step.2]
    rw [eq]
    exact extendedPull h dir
  have same : Parity.sweep H src dir a z = Parity.sweep M src dir a z := by
    funext i
    by_cases first : z = 0
    · simp only [Parity.sweep,ite_eq_left first]
    have q : (z-1)%4 ≠ 0 := by omega
    simp only [Parity.sweep,ite_eq_right first,ite_eq_right q]
  rw [same]
  exact Pulse.scan s e dir a

theorem extendsScan (h : H ≤ M) (f : MapAt) :
    Pulse.safe M (normalize H rawSlot f z) := by
  unfold Parity.normalize
  by_cases e : z < Parity.span H
  · simp only [ite_eq_left e]
    exact extendedScan h (by unfold own rawSlot;omega) (by decide) _ _
  simp only [ite_eq_right e]
  exact extendedScan h (by unfold own rawSlot;omega) (by decide) _ _

theorem cycleGuard (a : 112 ≤ k) (b : k < 128) :
    Pulse.safe M (fun _ => cycle n u r k z) := by
  intro i d
  unfold cycle
  split_ifs <;> apply Pulse.solo d rfl <;>
    simp [inputs,fresh,own,save,ceiling,result,inverseSlot] <;> omega

theorem checkGuard (h : H ≤ M) (a : 112 ≤ k) (c : k < 128) :
    Pulse.safe M (check H s n b k z) := by
  by_cases zero : z = 0
  · rw [check,ite_eq_left zero]
    exact fun _ d => Pulse.solo (a:=.fill false) d rfl (by unfold own;omega) trivial
  rw [check,ite_eq_right zero,gathered,stagesOf]
  unfold pulse
  by_cases r : (z-1)%checkTime H < Parity.scans H
  · simp only [ite_eq_left r]
    exact extendsScan h _
  simp only [ite_eq_right r]
  exact cycleGuard a c

end Gacs.Paper.Uniform.Live.Recover.Test

