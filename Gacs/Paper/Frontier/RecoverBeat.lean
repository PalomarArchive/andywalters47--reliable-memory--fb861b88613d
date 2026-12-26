module

public import Gacs.Paper.Frontier.RecoverPulse
public import Gacs.Paper.Frontier.RecoverSnap

/-! §§13.3,19.1. The three reads of a pending decoder window have exactly one active age, independent of the order of physical re-servicing. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading.Serving
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Live.Recover
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
variable {lowAge highAge : ℕ}
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

open scoped Control
open Parity.Pulse
variable {installed : Literal (Receiver.plan 305) 128} {g : Goal} {K : ℕ}
    (a : Assembly.Sized g K installed) {δ : ℝ} (j : Stage a.design δ)
variable (b : Deck j o lo hi pivot lowAge)
variable {l dst base z : ℕ}
open Parity.Height
open Frontier.Ribbon (duration clipped requested)

def cost (s : Level) := duration s (Recover.panel s Access.fixed)

structure Window (s : Level) (l dst base : ℕ) : Prop where
  source : l < 30
  target : dst < 30
  start : s.compute ≤ base
  stop : base + 3*cost s < s.process
  scheduled : ∀ i d, base ≤ d → d < base + 3*cost s →
    (⟨s,i,305⟩ : Live.Visit).compute (Live.clock s d) =
      (⟨s,i,305⟩ : Live.Visit).comp true l dst (2*s.Q+d-base)

include b


theorem pulse_beat {f : ℕ → Orders} (safe : Pulse.safe j.s.Q f)
    (start : j.s.compute ≤ base) (stop : base+3 < j.s.process)
    (u : ℕ → ℕ)
    (job : ∀ i d, base ≤ d → d < base + 3 →
      (⟨j.s,i,305⟩ : Live.Visit).compute (Live.clock j.s d) =
        (⟨j.s,i,305⟩ : Live.Visit).comp true l dst (u d))
    (exactly : ∀ i d, base ≤ d → d < base + 3 →
      requested j.s l dst (u d) i = if d=base+1 then f i else {}) :
    Beat j o lo hi base f := by
  refine ⟨start,stop.le,safe,?_⟩
  intro i on k ok q v date end' call left right
  have fire := exactly i _ left right
  have run := pulse a j b on date end' call (start.trans left) (by omega)
    (job i _ left right) ok
  have key := safe i on
  rw [fire] at run
  by_cases atAge : heightAt j o i q = base + 1
  · rw [ite_eq_left atAge] at run ⊢
    refine run (key.1.2.2 _) ?_
    by_cases idle : (f i).action k = .keep
    · rw [idle];trivial
    exact Pulse.lift (key.2 k idle).2 (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
  rw [ite_eq_right atAge] at run ⊢
  exact run rfl trivial

end
end Gacs.Paper.Frontier.WorkBand.Loading.Serving
