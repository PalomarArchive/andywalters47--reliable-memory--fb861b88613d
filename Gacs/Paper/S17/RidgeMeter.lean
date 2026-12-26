module

public import Gacs.Paper.S17.RidgePeriod

/-! Conditional combination of the two existing Die service counters. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

variable {s : Level} {h : Ten.Input (Control.S s)} {w : Control.D s}

/-- Remaining service on an ordinary deep face. The switch to the
fast reading cannot be charged without the handoff test below. -/
def holdCost (w : Control.D s) :=
  if 264 < w.slowWait.val then w.slowWait.val else Fourteen.left w.death

/-- A local handoff condition to test on the rule, not a law of every
current call. A fast countdown on this ordinary, protected face must
spend inside the final 264 positions of the other service. -/
def meterGuard (s : Level) :=
  ∀ (h : Ten.Input (Control.S s)) (w : Control.D s),
    Control.Follows h w → h.center.2.kind = .member → w.kind = .member →
    h.center.2.healing.val = 0 → ((Control.cells h).center.doomed = true → (Control.cells h).center.age.val ≤ s.U - 2*s.Q) →
    ¬Control.purgeHere h → 264 ≤ Fourteen.left w.death ∨
      h.center.2.slowWait.val ≤ 264 ∧ w.slowWait.val ≤ 264

/-- The raw slow count falls by at most one per actual live call,
including the malformed zero case. -/
theorem spend_slow (f : Control.Follows h w) (old : h.center.2.kind.live)
    (now : w.kind.live) : h.center.2.slowWait.val ≤ w.slowWait.val+1 := by
  have c : Control.continuing h (Control.change h) := ⟨old,f.kind ▸ now⟩
  have z : w.slowWait = Control.slowStep h := by
    obtain ⟨y,rfl⟩ := f.on now.1
    unfold Control.put
    split
    · exact False.elim (c.2.1 (by assumption))
    exact ite_eq_left c
  have small := h.center.2.slowWait.isLt
  have enough : h.center.2.slowWait.val ≤ h.center.2.slow.wait.val := le_max_left _ _
  rw [z,Control.slowStep,waitStep]
  split
  · simp only [loaded];omega
  split
  · simp only [loaded];omega
  simp only;omega

/-- Any failure to spend at most one must occur exactly at the
threshold of the two existing counters. -/
theorem spend_meter (f : Control.Follows h w) (old : h.center.2.kind.live)
    (now : w.kind.live) (pay : h.center.2.slowWait.val = 265 → 264 ≤ Fourteen.left w.death) :
    holdCost h.center.2 ≤ holdCost w + 1 := by
  have fast := spend_death f old now
  have slow := spend_slow f old now
  have cap := (Fourteen.range h.center.2.death (by decide : 0 < p₁)).2
  change Fourteen.left h.center.2.death ≤ 265 at cap
  unfold holdCost
  split_ifs <;> omega

/-- Every calm observation, including a first mark at a
higher neighbor, genuinely reloads the slow service. -/
theorem slow_reset (f : Control.Follows h w) (m : h.center.2.kind = .member)
    (y : w.kind = .member) (calm : ¬anyExposed (Control.read h)) :
    w.slowWait.val = 2838 := by
  have live : w.kind.live := by rw [y];trivial
  have c : Control.continuing h (Control.change h) :=
    ⟨by rw [m];trivial,f.kind ▸ live⟩
  have z : w.slowWait = Control.slowStep h := by
    obtain ⟨u,rfl⟩ := f.on live.1
    unfold Control.put
    split
    · exact False.elim (c.2.1 (by assumption))
    exact ite_eq_left c
  have off : ¬Control.marksKill h := fun q => calm ((Control.member_marks m).mp q).2
  simp [z,Control.slowStep,off,waitStep,loaded];rfl
end Stage

end
end Gacs.Paper.Frontier
