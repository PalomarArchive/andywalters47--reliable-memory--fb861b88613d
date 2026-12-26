module

public import Gacs.Paper.Time19.PulseOrder

/-! A physical switch into the draw age is unique on the warm strip. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Fifteen Gacs.Paper.Uniform
open Frontier.Caller Frontier.Caller.Field Stage WorkBand
open scoped Classical
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ} {lo hi t v w : Time} {pivot i : ℕ}

theorem zeroPoint (j : Stage D δ) (o : ℤ) : WorkBand.point j o 0 = o := by
  simp [WorkBand.point,Nineteen.place]

theorem priorHeight (b : Stretch j o lo hi pivot) (on : i < j.s.Q)
    (dv : v ≤ hi) (act : PhysicalRead j.A (WorkBand.point j o i) t v)
    (day : j.s.compute ≤ heightAt j o i t)
    (first : lo ≤ w) (last : w < v) :
    heightAt j o i w ≤ heightAt j o i t := by
  rcases le_total t w with h|h
  · unfold heightAt Ballot.ageAt
    rw [show j.h (WorkBand.point j o i) w = _ from act.held w h last]
    exact le_rfl
  by_cases d : j.s.compute ≤ heightAt j o i w
  · have warm := b.heated on first (last.le.trans dv) d
    exact b.strip.monotone on warm.le h (act.before.le.trans dv)
  omega

variable {g : Goal} {j : Stage (installed g) g.val} {u : ℕ}
    (b : Stretch j o lo hi pivot)

theorem pulsePaid (j : Stage (installed g) g.val) :
    j.s.compute ≤ pulse j.s-1 ∧ 1 ≤ pulse j.s ∧ pulse j.s < j.s.process := by
  have budget := charge (Ribbon.receiver305 g) j
  obtain ⟨a,c⟩ := clearTime (s:=j.s) budget
  have l := originTime j.s
  have d := (Live.Caller.Ballots.times none budget).2.2.2
  change firstAge j.s + 2*j.s.Q + 1 + 1 < j.s.process at d
  rw [pulseTime] at d
  omega

include b

theorem crossing (caught : Caught j o lo hi u)
    (dt : lo ≤ t) (dv : v ≤ hi)
    (act : PhysicalRead j.A (WorkBand.point j o 0) t v)
    (old : heightAt j o 0 t + 1 = pulse j.s)
    (next : heightAt j o 0 v = pulse j.s) : v = u := by
  have on : 0 < j.s.Q := by have := (stages j.s).1;omega
  have paid := pulsePaid j
  have top := caught.post
  obtain ⟨q,warm,read,day⟩ := caught.pre
  rcases lt_trichotomy v (u:Time) with h|h|h
  · have e := priorHeight b on caught.ends read (day.symm ▸ paid.1) (dt.trans act.before.le) h
    omega
  · exact h
  have e := priorHeight b on dv act (by omega) (le_self_add.trans caught.warm.le) h
  omega

end
end Gacs.Paper.Frontier.Time19
