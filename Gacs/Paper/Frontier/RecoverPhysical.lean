module

public import Gacs.Paper.Frontier.RecoverBeat

/-! §19.1. The reader on the real staggered trace. The window is pure arithmetic on the Visit calendar and independent of data or future successful observations. -/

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

private theorem times {a n k b m : ℕ} (f : a ≤ n) (h : n+3*k < b) (e : m < k) :
    a ≤ n+3*m ∧ n+3*m+3 < b ∧ n+3*m+3 ≤ n+3*k := by omega

private theorem subwindow {q d n m : ℕ} (h : n+3*m ≤ d) (l : d < n+3*m+3) :
    2*q+3*m ≤ 2*q+d-n ∧ 2*q+d-n < 2*q+3*(m+1) ∧
    (2*q+d-n = 2*q+3*m+1 ↔ d=n+3*m+1) := by omega

include b

theorem service (job : Window j.s l dst base) (e : z < cost j.s) :
    Beat j o lo hi (base+3*z)
      (clipped j.s (Recover.panel j.s Access.fixed) l (Receiver.out dst) z) := by
  obtain ⟨start,stop,finish⟩ := times job.start job.stop e
  have safe := Frontier.Ribbon.clippedSafe (s:=j.s) (d:=Receiver.out dst)
    a.scale a.width (a.headerWidth j.n) job.source (Receiver.below job.target) z
  refine pulse_beat (l:=l) (dst:=dst) a j b safe start stop
    (fun d => 2*j.s.Q+d-base) (fun i d h k => job.scheduled i d ((Nat.le_add_right _ (3*z)).trans h) (k.trans_le finish)) ?_
  intro i d h k
  obtain ⟨u,v,side⟩ := subwindow (q:=j.s.Q) h k
  exact (Frontier.Ribbon.firing (s:=j.s) (z:=z) (i:=i) (t:=2*j.s.Q+d-base)
    job.source job.target e u v).trans (if_congr side rfl rfl)

theorem physical {c : ℕ → ℕ → Time} (dates : Bounded j o lo hi c lowAge highAge)
    (job : Window j.s l dst base) (start : lowAge ≤ base) (stop : base + 3*cost j.s ≤ highAge) :
    Plays (carrierWidth j.s) (trace j o c base) 0 (cost j.s)
      (Frontier.Ribbon.decoder j.s (Recover.panel j.s Access.fixed) l (Receiver.out dst)) :=
  Frontier.Ribbon.decoder_plays (s:=j.s) a.scale a.width (sampled b dates start stop (fun _ h => service a j b job h))

end
end Gacs.Paper.Frontier.WorkBand.Loading.Serving
