module

public import Gacs.Paper.Uniform.LiveBank23

/-! §18.3. The calendar of the installed selector, as plain arithmetic. Slot `q` (1 to 512)
begins at age `q*spacing`: that one call resets; the next `4096Q-1` ages listen; nothing else in
the slot does either. So the pair held at age `q*spacing+4096Q` is what the call at the age just
before wrote. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Seal23

variable {s : Twelve.Level} {q r : ℕ}

theorem slot_div (pos : 0 < spacing s) (lt : r < spacing s) : (q*spacing s+r)/spacing s = q := by
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt lt,Nat.zero_add]

theorem slot_mod (lt : r < spacing s) : (q*spacing s+r)%spacing s = r := by
  rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lt]

/-- The first age of a slot resets. -/
theorem resets (pos : 0 < spacing s) (low : 0 < q) (high : q ≤ 512) :
    resetting s (q*spacing s) = true := by
  have d := slot_div (q:=q) (r:=0) pos pos
  have m := slot_mod (s:=s) (q:=q) (r:=0) pos
  rw [Nat.add_zero] at d m
  unfold resetting
  rw [d,m]
  simp [low,high]

/-- Inside the window a call listens and does not reset. -/
theorem listens (wide : 4096*s.Q ≤ spacing s) (low : 0 < q) (high : q ≤ 512)
    (r0 : 0 < r) (r1 : r < 4096*s.Q) :
    listening s (q*spacing s+r) = true ∧ resetting s (q*spacing s+r) = false := by
  have lt : r < spacing s := r1.trans_le wide
  have pos : 0 < spacing s := r0.trans lt
  have d := slot_div (q:=q) pos lt
  have m := slot_mod (q:=q) lt
  unfold listening resetting
  rw [d,m]
  refine ⟨by simp [low,high,r0,r1],?_⟩
  have : r ≠ 0 := by omega
  simp [this]

/-- After the window, and before the next slot, a call neither listens nor resets. -/
theorem rests (r0 : 4096*s.Q ≤ r) (r1 : r < spacing s) :
    listening s (q*spacing s+r) = false ∧ resetting s (q*spacing s+r) = false := by
  have pos : 0 < spacing s := (Nat.zero_le r).trans_lt r1
  have d := slot_div (q:=q) pos r1
  have m := slot_mod (q:=q) r1
  have z : r ≠ 0 := by
    intro e
    subst e
    have q0 : s.Q = 0 := by omega
    rw [spacing,q0,Nat.mul_zero] at pos
    exact lt_irrefl 0 pos
  unfold listening resetting
  rw [d,m]
  have a : ¬ r < 4096*s.Q := by omega
  exact ⟨by simp [a],by simp [z]⟩

/-- The last call of the window: the one whose result stands at the cut. -/
theorem last (wide : 4096*s.Q ≤ spacing s) (hq : 0 < s.Q) (low : 0 < q) (high : q ≤ 512) :
    listening s (q*spacing s+4096*s.Q-1) = true ∧ resetting s (q*spacing s+4096*s.Q-1) = false := by
  have e : q*spacing s+4096*s.Q-1 = q*spacing s+(4096*s.Q-1) := by omega
  rw [e]
  exact listens wide low high (by omega) (by omega)

#print axioms resets
#print axioms listens
#print axioms rests
#print axioms last
end Gacs.Paper.Uniform.Live.Seal23
