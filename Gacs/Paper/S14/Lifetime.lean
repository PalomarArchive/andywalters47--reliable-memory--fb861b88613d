module

public import Gacs.Paper.S14.Chain

/-! Remaining service under 14.2, including a
paused, cancelled or reset invocation. A single
timer shared by all invocations is a hypothesis
about the actual table, not presumed. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {d : ℕ}

def rest (x : Option (Timer d)) : ℕ := x.elim 0 left

def served (x : Timer d) (o : Option (Timer d)) :=
  o = next x ∨ o = some x ∨ o = some {x with wait := loaded d} ∨ o = some (fresh d)

/-- Each of one Die action, no action, reloading
the delay, or a complete reset removes at most one
remaining active call. -/
theorem charged (p : 0 < d) {x : Timer d} {o : Option (Timer d)}
    (a : served x o) : left x ≤ rest o + 1 := by
  have m := x.wait.isLt
  rcases a with e|e|e|e <;> rw [e]
  · cases k : next x with
    | none => rw [(last x p).1.mp k]; simp [rest]
    | some y => rw [drops _ p k]; exact le_rfl
  · exact Nat.le_succ _
  · change _ ≤ left {x with wait := loaded d} + 1
    simp only [left,loaded,p.ne',ite_false]
    split_ifs <;> omega
  · change _ ≤ left (fresh d) + 1
    simpa [left,fresh,loaded,p.ne',two_mul] using (range x p).2

variable {s : Level} {S D : Type} (F : S → Actor s) (c : S → Counter d)

def meter (z : S) : Timer d := ⟨(F z).dying.self,c z⟩
def status (z : S) := if (F z).kind.live then some (meter F c z) else none
def remaining (z : S) := rest (status F c z)

/-- A live record with its announcement off has
more than d remaining calls, even starting from a
corrupted counter. -/
theorem unannounced {z : S} (p : 0 < d) (l : (F z).kind.live)
    (u : (F z).dying.self = false) : d < remaining F c z := by
  rw [remaining,status,ite_eq_left l]
  change d < left (meter F c z)
  simp only [left,meter,u,Bool.false_eq_true,ite_false]
  split <;> omega

/-- A record with positive remaining service is live. -/
theorem alive_of_pos {z : S} (o : 0 < remaining F c z) : (F z).kind.live := by
  by_contra a
  simp [remaining,status,rest,a] at o

def deathCalls (M : Ten.Rob S D) :=
  ∀ u z, Ten.produced M.L M.Tr u z → (F u.center).kind.live →
    served (meter F c u.center) (status F c z)

/-- Death accounting for actual legal updates,
including ones where legality gives only an existential
neighborhood. -/
theorem costs {M : Ten.Rob S D} {z z' : S} (p : 0 < d)
    (a : deathCalls F c M) (w : Ten.allowed M.L M.Tr z z')
    (l : (F z).kind.live) : remaining F c z ≤ remaining F c z' + 1 := by
  obtain ⟨u,rfl,k⟩ := w
  rw [remaining,status,ite_eq_left l]
  exact charged p (a u _ k l)

end
end Gacs.Paper.Fourteen
