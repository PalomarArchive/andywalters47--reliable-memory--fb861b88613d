module

public import Gacs.Paper.Time19.LaterVisit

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
variable {g : Goal} {j : Stage (installed g) g.val} {i : ℕ} {k y : Time}
    (b : Stretch j o lo hi pivot) (h : Later j o lo hi i k t y)

theorem countAt (eq : j.h o q = j.h o w) : left j o q = left j o w :=
  congrArg (fun x => (j.cell x).2.marchWait.val) eq

theorem phaseAt (eq : j.h o q = j.h o w) : level j o q = level j o w :=
  congrArg (fun x => (j.A.F x).age.val) eq

include b h

theorem Later.waiting (dt : lo ≤ q) (pre : q < t) (phase : level j o q = pulse j.s) :
    130 < left j o q := by
  have iq : (i:Time) ≤ q := le_of_not_gt (fun d => (firstPulse b h.anchor dt d).ne phase)
  rcases lt_or_ge q k with before|after
  · rw [countAt (j:=j) (throughout j.ground.regular.right h.first iq before),h.reload]
    decide
  rw [countAt (j:=j) (throughout j.ground.regular.right h.second after pre),h.one.2]
  decide

theorem Later.beyond (dt : lo ≤ q) (phase : firstAge j.s ≤ level j o q) : y ≤ q := by
  rw [pulseTime] at phase
  have iq : (i:Time) ≤ q :=
    le_of_not_gt (fun d => (firstPulse b h.anchor dt d).not_ge (by omega))
  rcases lt_or_ge q k with before|after
  · rw [phaseAt (j:=j) (throughout j.ground.regular.right h.first iq before),h.date] at phase
    omega
  rcases lt_or_ge q t with middle|endOf
  · rw [phaseAt (j:=j) (throughout j.ground.regular.right h.second after middle),h.one.1] at phase
    omega
  by_contra! low
  rw [phaseAt (j:=j) (throughout j.ground.regular.right h.read endOf low),h.two.1] at phase
  omega

theorem Later.past (dt : q ≤ hi) (after : y ≤ q) : pulse j.s ≤ level j o q := by
  have on : 0 < j.s.Q := by have := (stages j.s).1;omega
  have low := h.first.1.le.trans (h.second.1.le.trans (h.read.1.le.trans after))
  have warm := b.heated on (le_self_add.trans h.anchor.warm.le) h.anchor.ends
    (show j.s.compute ≤ heightAt j o 0 i from by
      rw [atRoot,h.date];have := pulsePaid j;omega)
  have age : heightAt j o 0 i ≤ heightAt j o 0 q := b.strip.monotone on warm.le low dt
  rw [atRoot,atRoot,h.date] at age
  exact age

end
end Gacs.Paper.Frontier.Time19
