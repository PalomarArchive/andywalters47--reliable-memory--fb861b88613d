module

public import Gacs.Paper.Uniform.LivePinout

/-! §19.6. A common run of Q capture switches and the
individual last-age read of each member. The argument
counts calls, with the original 132-call advancement. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Twelve Template
noncomputable section

variable (s : Level) (r : Fin 3) (i : ℤ)

def gather := 132*(origin s r + 3*Eval.unit s+2)+65*s.Q

theorem settle (h : 6*s.Q ≤ Eval.unit s) :
    paidAt s r ≤ gather s r ∧ gather s r + s.Q < nextRound s r := by
  have d := (stages s).1
  have v : 4*Eval.unit s ≤ Eval.span s := by unfold Eval.unit; omega
  unfold gather paidAt nextRound
  omega

theorem atSource {t : ℕ} (a : inside s i) (h : gather s r ≤ t) :
    origin s r + 3*Eval.unit s+2 ≤ count s i t := by
  have j := sides s i a
  unfold gather at h
  unfold count
  omega

def finalBound := 132*s.process+65*s.Q
def reachable (t : ℕ) := 132*s.process ≤ t+1 ∧ t ≤ finalBound s

theorem through {t : ℕ} (h : t ≤ finalBound s) : t < 132*s.U := by
  have q := (stages s).1
  unfold finalBound at h
  unfold Level.U Level.stop Level.growing
  omega

theorem beforeGate (h : 6*s.Q ≤ Eval.unit s) {t : ℕ} (u : reachable s t) :
    gather s r+s.Q ≤ t := by
  have g := (settle s r h).2
  have k := horizon s r
  exact Nat.le_of_lt_succ (g.trans_le (k.trans u.1))

variable {x : Sample} {t : ℕ} (l : x.s = s) (d : Eval.age x = count s i t)

include l d in
theorem block (h : Eval.collect x r) : count s i t < origin s r + Eval.span s := by
  obtain ⟨b,q⟩ := h.1
  have e := h.2.1
  unfold Eval.block at e
  rw [d,l] at b q e
  have pos : 0 < Eval.span s := by
    have z : s.process = s.compute+s.compute := rfl
    have m : s.Q ≤ s.compute := Fabric.available s
    have n := (stages s).1
    unfold Eval.span
    omega
  have g := (Nat.div_lt_iff_lt_mul pos).mp (show (count s i t - s.compute) / Eval.span s <
    r.val+1 by omega)
  rw [Nat.succ_mul] at g
  unfold origin
  omega

include l d in
theorem stop (a : inside s i) (h : gather s r ≤ t)
    (e : count s i t < origin s r + Eval.span s) :
    Eval.collect x r ∧ ¬Eval.running x ∧ ¬Eval.reset x := by
  have u := atSource s r i a h
  obtain ⟨f,g,y,k⟩ := active s i r (by omega) e
  have j : 3*Eval.unit s+1 < offset s i r t := by unfold offset; omega
  have z : Eval.active x := by unfold Eval.active; rw [d,l]; exact ⟨f,g⟩
  have n : Eval.tick x = offset s i r t := by unfold Eval.tick; rw [d,l]; exact y
  have v : Eval.block x = r.val := by unfold Eval.block; rw [d,l]; exact k
  refine ⟨⟨z,v,by rw [n,l]; exact j⟩,?_,?_⟩
  · intro y
    have r := y.2.2
    rw [n,l] at r
    omega
  intro y
  have q := y.2
  rw [n,l] at q
  omega

end
end Gacs.Paper.Uniform.Live.Desk.Wave

