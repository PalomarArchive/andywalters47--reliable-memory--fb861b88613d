module

public import Gacs.Paper.Uniform.Dispatch

/-! I → 19.5. Width, one-place radix and indexed bit of a
temporary string (9.9, p.87). Repeatedly discard one old
low bit, incrementing a physical counter after each nonzero
test. For the radix, run exactly that many charged shifts.
The same short-circuit seek as Param handles arbitrary indices. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Process
open Nine
variable {m q : ℕ} {p : Bits}

theorem length_bound {x : ℕ} (h : x < 2^q) : bitWidth x ≤ q :=
  Nat.clog_le_of_le_pow h

theorem numeric_length {x : ℕ} (h : x ≠ 0) : bitWidth x = x.log2+1 := by
  apply Nat.le_antisymm (length_bound Nat.lt_log2_self)
  exact (Nat.log2_lt h).mpr (Nat.le_pow_clog (by decide) (x+1))

theorem one_shorter {x : ℕ} (h : 0 < x) : bitWidth x = bitWidth (x/2)+1 := by
  have k : x+1 ≤ 2^bitWidth x := Nat.le_pow_clog (by decide) _
  have j : x/2+1 ≤ 2^bitWidth (x/2) := Nat.le_pow_clog (by decide) _
  apply Nat.le_antisymm
  · apply length_bound
    rw [pow_succ]
    omega
  have r : 0 < bitWidth x := by rw [numeric_length h.ne']; omega
  obtain ⟨u,e⟩ := Nat.exists_eq_succ_of_ne_zero r.ne'
  rw [e,pow_succ] at k
  rw [e]
  apply Nat.succ_le_succ
  apply length_bound
  omega

def increase : Process ℕ ℕ := withOne.seq plus

def peelCount : Process (ℕ × ℕ) (ℕ × ℕ) :=
  (positive.retain ℕ).branch
    (((pop.retain ℕ).seq (increase.second ℕ)).seq (keep _ true)) (keep _)

private theorem endCount (b : ℕ) : peelCount.loop.Run m p (0,b) 4 (0,b) false := by
  have k := positive_run (p := p) (m := m) 0 (by positivity)
  rw [decide_eq_false (by decide : ¬0 < (0:ℕ))] at k
  exact ((k.retain b).no (keeps _ false) _).last

private theorem countPass (x b : ℕ) (h : x < 2^q) (e : 0 < m) (fit : x < 2^m) :
    peelCount.loop.Run m p (x,b) (10*q+4) (0,b+bitWidth x) false := by
  induction q generalizing x b with
  | zero =>
    have hx : x = 0 := by rw [pow_zero] at h; omega
    simpa [hx,bitWidth] using (endCount (m := m) (p := p) b)
  | succ q ih =>
    by_cases hx : x = 0
    · subst x
      rw [bitWidth,Nat.clog_one_right,Nat.add_zero]
      exact (endCount _).bound (by omega)
    have u := positive_run (p := p) x fit
    have hz : 0 < x := by omega
    rw [decide_eq_true hz] at u
    have a := (with_one (p := p) b e).seq (plus_run _ _)
    have v := ((pop_run (p := p) x fit).retain b).seq (a.second _)
    have w := (u.retain b).yes (v.seq (keeps _ true)) (keep _)
    rw [pow_succ] at h
    rw [one_shorter hz,add_comm (bitWidth (x/2)),← add_assoc]
    exact (w.more (ih (x/2) (b+1) (by omega) (by omega))).bound (by omega)

def measureBits : Process ℕ ℕ :=
  (peelCount.loop.fromPort (A := ℕ) (fun t => (t,false))).port Prod.snd

theorem measure_run (x : ℕ) (h : x < 2^q) (e : 2*q+1 ≤ m) :
    measureBits.Run m p x (10*q+4) (bitWidth x) false := by
  have g := countPass (p := p) (m := m) x 0 h (by omega)
    (h.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [zero_add] at g
  exact (g.fromPort (A := ℕ) (fun t => (t,false)) (x := x) (by
    intro i
    change (_,false) = (_,Nat.testBit 0 i)
    simp)).port _ (fun _ => rfl)

def placeValue : Process ℕ ℕ := (measureBits.seq withOne).seq shift

theorem place_run (x : ℕ) (h : x < 2^q) (e : 2*q+1 ≤ m) :
    placeValue.Run m p x (22*q+13) (2^bitWidth x) false := by
  have l := length_bound h
  have k := ((measure_run (p := p) _ h e).seq (with_one _ (by omega))).seq
    (shift_run _ _ (counter (by omega)))
  rw [Nat.shiftLeft_eq,one_mul] at k
  exact k.bound (by omega)

theorem at_bit (x i : ℕ) (h : x < 2^m) (l : i < 2^m) (e : 0 < m) :
    symbol.Run m p (i,x) (14*m+10) (x.testBit i).toNat false := by
  have a : (digits x).length ≤ m := by
    rw [digits,binary,List.length_ofFn]
    by_cases k : x = 0
    · subst x; simpa using (show 1 ≤ m from e)
    exact (Nat.log2_lt k).mpr h
  have b := symbol_run (p := p) _ _ a l e
  rwa [← bit_value,digits_value] at b

end Gacs.Paper.Uniform.Process
