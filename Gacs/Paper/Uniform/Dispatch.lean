module

public import Gacs.Paper.Uniform.Param

/-! I → §9.6. Decode the numerical opcode and dispatch to the
fixed arithmetic and vote routines. All tag decrements concern
a value in the actual description. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Reader
open Nine Process
open Strong (Triple)
noncomputable section

abbrev Function3 := Process TripleReg ℕ
variable {m q : ℕ} {p : Bits}

def majority (a b c : ℕ) := ((a &&& b) ||| (b &&& c)) ||| (c &&& a)
def majorityCode : Function3 := wire (fun x => vote x.1 x.2.1 x.2.2)

theorem vote_bit (a b c i : ℕ) : (majority a b c).testBit i =
    vote (a.testBit i) (b.testBit i) (c.testBit i) := by
  simp only [majority,Nat.testBit_or,Nat.testBit_and,vote]

def front (f : Process (ℕ × ℕ) ℕ) : Function3 :=
  f.fromPort (fun z => (z.1,z.2.1))

def operationAt : ℕ → Function3
  | 0 => wire Prod.fst
  | 1 => (front plus).seq (keep _)
  | 2 => front Process.sub
  | 3 => front Process.times
  | 4 => front (divide.port Prod.fst)
  | 5 => front (divide.port Prod.snd)
  | _ => majorityCode

def numerical (a b c : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => a+b
  | 2 => a-b
  | 3 => a*b
  | 4 => a/b
  | 5 => a%b
  | _ => majority a b c

theorem operation_run (i a b c : ℕ) (ha : a < 2^q) (hb : b < 2^q) (e : 2*q+1 ≤ m) :
    (operationAt i).Run m p (a,b,c) (24*m+11) (numerical a b c i) false := by
  have u := ha.trans_le (Nat.pow_le_pow_right (by decide) (show q ≤ m by omega))
  have v := hb.trans_le (Nat.pow_le_pow_right (by decide) (show q ≤ m by omega))
  have one : (front plus).Run m p (a,b,c) 1 (a+b) (carry a b m) :=
    (plus_run _ _).fromPort _ (fun _ => rfl)
  have s : (front Process.sub).Run m p (a,b,c) 3 (a-b) false :=
    (sub_run _ _ u v).fromPort _ (fun _ => rfl)
  have t : (front Process.times).Run m p (a,b,c) (10*m+4) (a*b) false :=
    (times_run _ _ u).fromPort _ (fun _ => rfl)
  have d := divide_run (p := p) _ _ ha hb e
  have d₁ : (front (divide.port Prod.fst)).Run m p (a,b,c) (24*q+11) (a/b) false :=
    (d.port (C := ℕ) Prod.fst (z := a/b) (fun _ => rfl)).fromPort _ (fun _ => rfl)
  have d₂ : (front (divide.port Prod.snd)).Run m p (a,b,c) (24*q+11) (a%b) false :=
    (d.port (C := ℕ) Prod.snd (z := a%b) (fun _ => rfl)).fromPort _ (fun _ => rfl)
  match i with
  | 0 =>
    have w : (operationAt 0).Run m p (a,b,c) 1 a false := wires _ _ (fun _ => rfl)
    exact w.bound (by omega)
  | 1 => exact (one.seq (keeps _ false)).bound (by omega)
  | 2 => exact s.bound (by omega)
  | 3 => exact t.bound (by omega)
  | 4 => exact d₁.bound (by omega)
  | 5 => exact d₂.bound (by omega)
  | _ + 6 =>
    have w : majorityCode.Run m p (a,b,c) 1 (majority a b c) false :=
      wires _ _ (fun i => (vote_bit a b c i).symm)
    exact w.bound (by omega)

def dispatch (f : ℕ → Function3) : ℕ → Process (ℕ × TripleReg) ℕ
  | 0 => (f 0).fromPort Prod.snd
  | n+1 => (down.retain TripleReg).branch (dispatch (fun i => f (i+1)) n)
      ((f 0).fromPort Prod.snd)

theorem dispatch_run (f : ℕ → Function3) (n i v t : ℕ) (x : TripleReg) (l : i ≤ n)
    (fit : i < 2^m) (h : (f i).Run m p x t v false) :
    (dispatch f n).Run m p (i,x) (8*n+t) v false := by
  induction n generalizing i f with
  | zero =>
    have eq : i=0 := by omega
    subst i
    rw [dispatch,Nat.mul_zero,zero_add]
    exact h.fromPort _ (fun _ => rfl)
  | succ n ih =>
    rw [dispatch]
    cases i with
    | zero =>
      have z := (down_zero (m := m) (p := p)).retain x
      have g := h.fromPort (A := ℕ × TripleReg) Prod.snd (x := (0,x)) (fun _ => rfl)
      exact (z.no g _).bound (by omega)
    | succ i =>
      have z := (down_succ (p := p) i fit).retain x
      have g := ih (fun j => f (j+1)) i (by omega) (by omega) h
      exact (z.yes g _).bound (by omega)

def standard := dispatch operationAt 6

theorem builtin_run (i a b c : ℕ) (hi : i ≤ 6) (l : i < 2^m)
    (ha : a < 2^q) (hb : b < 2^q) (e : 2*q+1 ≤ m) :
    standard.Run m p (i,a,b,c) (24*m+59) (numerical a b c i) false :=
  (dispatch_run _ 6 i _ _ _ hi l (operation_run i a b c ha hb e)).bound (by omega)

end
end Gacs.Paper.Uniform.Reader
