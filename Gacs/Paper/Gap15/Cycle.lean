module

public import Gacs.Paper.S17.WaveRun

/-! §§16–17 → §19.5. Absolute and reduced ages on a full row through arbitrarily many work periods. No change of clock at a period boundary. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Turn

open MeasureTheory Eleven Twelve Thirteen Fourteen Control
open Ten (Input)
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {x : ℤ} {i : Input (Control.S s)} {m k d t : ℕ} {j : Bool}

variable {b : Bool} {y : ℤ} {v w : D s} {r : ℤ → Control.S s}

/-- At address x, the d initial delays are paid only once.
The continuing work clock is the number of completed increments
reduced modulo U, including a return to zero at each Finish. -/
def clockAt (s : Level) (x : ℤ) (t : ℕ) := laps (dist s x) t % s.U

/-- Physical fields needed at the next read. The program's
result register is deliberately absent from this invariant. -/
structure Cycling (b : Bool) (x : ℤ) (t : ℕ) (z : D s) : Prop where
  here : z.kind = .member
  site : z.core.val.addr.val = x
  age : z.core.val.age.val = clockAt s x t
  live : z.core.val.doomed = false
  bit : z.core.val.color = b
  cold : z.core.val.frozen.val = 0
  phase : z.marchWait.val = owed (dist s x) t
  deep : ∀ j, Control.holds (t+1) z j
  awake : z.death.dying = false

def rowAt (b : Bool) (r : ℤ → Control.S s) (t : ℕ) :=
  ∀ x, Cycling b (seat s x) t (r x).2

namespace Cycling

/-- The visible finite clock is the residue of its actual
number of advances since the start. -/
theorem count (a : Cycling b x t v) :
    represents v.core.val (laps (dist s x) t) := by
  rw [represents,a.age,clockAt,Int.cast_natCast,ZMod.natCast_mod]

theorem orientation (a : Cycling b x t v) (c : Cycling b y t w) :
    Thirteen.ahead v.core.val w.core.val ↔ dist s x < dist s y := by
  rw [Thirteen.ahead,centerDist,centerDist,a.site,c.site]
  unfold dist
  rw [abs_eq_max_neg,abs_eq_max_neg]
  omega

/-- The unwrapped wave has directed jumps of zero or one,
so both ordinary and split-work sibling tests hold. -/
theorem neighbors (a : Cycling b x t v) (c : Cycling b y t w)
    (l : 0 ≤ x ∧ x < s.Q) (h : 0 ≤ y ∧ y < s.Q)
    (e : y = x+sign j) : siblings v.core.val w.core.val j := by
  have m : Matched v.core.val w.core.val j :=
    ⟨⟨a.here,by rw [a.site]; exact l⟩,⟨c.here,by rw [c.site]; exact h⟩,
     by rw [a.site,c.site,e],a.bit.trans c.bit.symm⟩
  apply adjacent m a.count c.count
  have f : centerDist v.core.val = (dist s x : ℤ) := by simp [centerDist,dist,a.site]
  have g : centerDist w.core.val = (dist s y : ℤ) := by simp [centerDist,dist,c.site]
  rw [height,height,f,g]
  rcases adjacent_dist s e with z|z
  · rw [z]
    have := layer_at (dist s x) t
    omega
  rw [z]
  have := layer_at (dist s y) t
  omega

/-- The next advance of a last-age member really wraps to
zero. No other value wraps on the same increment. -/
theorem after_one {n : ℕ} (s : Level) :
    (n+1)%s.U = if n%s.U = s.U-1 then 0 else n%s.U + 1 := by
  have big := Fifteen.long_age s
  have h := Nat.mod_lt n (show 0 < s.U by omega)
  rw [← Nat.mod_add_mod]
  split
  · rw [show n%s.U + 1 = s.U by omega,Nat.mod_self]
  exact Nat.mod_eq_of_lt (by omega)

end Cycling

end
end Gacs.Paper.Seventeen.Turn
