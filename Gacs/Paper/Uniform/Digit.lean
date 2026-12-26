module

public import Gacs.Paper.Uniform.Arguments

/-! I → §9.6, quotient and remainder. One binary long-division
step uses the old remainder, divisor and quotient registers.
The comparison is with a value strictly below twice the divisor. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Process
open Nine
variable {m : ℕ} {p : Bits}

def highBit (b : Bool) : Process TripleReg TripleReg :=
  if b then
    let r : Process TripleReg ℕ := minusBit.fromPort (fun z => (z.1,z.2.1))
    let q : Process TripleReg ℕ := (push true).fromPort (fun z => z.2.2)
    (r.zip q).save.port (fun z => (z.1.1,z.2.2.1,z.1.2))
  else ((push false).second ℕ).second ℕ

def takeDigit : Process TripleReg TripleReg :=
  let test : Process TripleReg TripleReg :=
    (less.fromPort (A := TripleReg) (fun z : Bool × Bool × Bool =>
      (z.1,z.2.1))).save.port Prod.snd
  (test.branch (highBit false) (highBit true)).seq (keep _ true)

def bring (b : Bool) : Process TripleReg TripleReg :=
  ((push b).retain (ℕ × ℕ)).seq takeDigit

private theorem smaller (u y q : ℕ) (hy : y < 2^m) (l : u < y) :
    takeDigit.Run m p (u,y,q) 7 (u,y,2*q) true := by
  have a := (less_run (p := p) u y (l.trans hy) hy).fromPort (A := TripleReg)
    (fun z : Bool × Bool × Bool => (z.1,z.2.1)) (x := (u,y,q)) (fun _ => rfl)
  rw [decide_eq_true l] at a
  have t := a.save.port (C := TripleReg) Prod.snd (z := (u,y,q)) (fun _ => rfl)
  have d := ((push_run (p := p) (m := m) q false).second y).second u
  simp only [Bool.toNat_false,add_zero] at d
  have f : (highBit false).Run m p (u,y,q) 1 (u,y,2*q) ((2*q).testBit m) := d
  exact ((t.yes f (highBit true)).seq (keeps _ true)).bound (by decide)

private theorem larger (u y q : ℕ) (hu : u < 2^m) (l : y ≤ u) :
    takeDigit.Run m p (u,y,q) 7 (u-y,y,2*q+1) true := by
  have a := (less_run (p := p) u y hu (l.trans_lt hu)).fromPort (A := TripleReg)
    (fun z : Bool × Bool × Bool => (z.1,z.2.1)) (x := (u,y,q)) (fun _ => rfl)
  rw [decide_eq_false (not_lt_of_ge l)] at a
  have t := a.save.port (C := TripleReg) Prod.snd (z := (u,y,q)) (fun _ => rfl)
  have r := (minus_run (p := p) (m := m) u y l).fromPort (A := TripleReg)
    (fun z : Bool × Bool × Bool => (z.1,z.2.1)) (x := (u,y,q)) (fun _ => rfl)
  have v := (push_run (m := m) (p := p) q true).fromPort (A := TripleReg)
    (fun z : Bool × Bool × Bool => z.2.2) (x := (u,y,q)) (fun _ => rfl)
  have d : (highBit true).Run m p (u,y,q) 3 (u-y,y,2*q+1) ((2*q+1).testBit m) :=
    (r.zip v).save.port _ (fun _ => rfl)
  exact (t.no d (highBit false)).seq (keeps _ true)

/-- Long division one bit at a time, starting with any previous
dividend x and appending the low bit b on the right. -/
theorem bring_run (b : Bool) (x y : ℕ) (hy : 0 < y) (e : 2*y ≤ 2^m) :
    (bring b).Run m p (x%y,y,x/y) 9
      ((2*x+b.toNat)%y,y,(2*x+b.toNat)/y) true := by
  let u := 2*(x%y)+b.toNat
  have r := Nat.mod_lt x hy
  have h := Bool.toNat_le b
  have t : u < 2*y := by unfold u; omega
  have a := (push_run (p := p) (m := m) (x%y) b).retain (y,x/y)
  have k : 2*x+b.toNat = y*(2*(x/y))+u := by
    unfold u
    calc
      _ = 2*(y*(x/y)+x%y)+b.toNat := by rw [Nat.div_add_mod]
      _ = _ := by ring
  rw [k,Nat.mul_add_div hy,Nat.add_comm (y*(2*(x/y))),Nat.add_mul_mod_self_left]
  by_cases l : u < y
  · rw [Nat.div_eq_of_lt l,Nat.mod_eq_of_lt l,add_zero]
    exact a.seq (smaller _ _ _ (by omega) l)
  have z : u/y = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [Nat.mod_eq_sub_mul_div (x := u),z,mul_one]
  exact a.seq (larger _ _ _ (by omega) (by omega))

end Gacs.Paper.Uniform.Process
