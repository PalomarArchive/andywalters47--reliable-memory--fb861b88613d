module

public import Gacs.Paper.Uniform.Arithmetic

/-! I → §9.2. Counted passes for field offsets and parameter
indices. An unbounded numeric argument is not a finite-control
loop count. The interpreter decrements a physical register. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Process
open Nine
variable {m n k : ℕ} {p : Bits}

def sub : Process (ℕ × ℕ) ℕ :=
  less.save.branch (bit false) (minusBit.fromPort Prod.snd)

theorem sub_run (x y : ℕ) (hx : x < 2^m) (hy : y < 2^m) :
    sub.Run m p (x,y) 3 (x-y) false := by
  have l := (less_run (p := p) x y hx hy).save
  by_cases e : x < y
  · rw [decide_eq_true e] at l
    rw [Nat.sub_eq_zero_of_le e.le]
    have pos : 0 < m := by
      by_contra! u
      rw [show m = 0 by omega,pow_zero] at hy
      omega
    exact l.yes (zero _ pos) _
  rw [decide_eq_false e] at l
  have f := minus_run (m := m) (p := p) x y (by omega)
  have z : carry (x-y) y m = false := by
    simp [carry,Nat.sub_add_cancel (le_of_not_gt e),Nat.div_eq_of_lt hx]
  rw [z] at f
  exact l.no (f.fromPort _ (fun _ => rfl)) _

def positive : Process ℕ ℕ :=
  (less.fromPort (A := ℕ) (fun x => (false,x))).save.port Prod.snd

theorem positive_run (x : ℕ) (hx : x < 2^m) :
    positive.Run m p x 1 x (decide (0 < x)) := by
  have h : (less.fromPort (A := ℕ) (fun x => (false,x))).Run m p x 1 0
      (decide (0 < x)) := by
    apply (less_run 0 x (by omega) hx).fromPort
    intro i; change (false,_) = (Nat.testBit 0 i,_); simp
  exact h.save.port _ (fun _ => rfl)

def withOne : Process ℕ (ℕ × ℕ) :=
  (bit (A := ℕ) true).save.port (fun z => (z.2,z.1))

theorem with_one (x : ℕ) (e : 0 < m) : withOne.Run m p x 1 (x,1) false :=
  (one x e).save.port _ (fun _ => rfl)

def down : Process ℕ ℕ :=
  positive.branch ((withOne.seq minusBit).seq (keep ℕ true)) (keep ℕ)

theorem down_zero : down.Run m p 0 3 0 false := by
  have z := positive_run (m := m) (p := p) 0 (by positivity)
  rw [decide_eq_false (by decide : ¬0 < (0:ℕ))] at z
  exact z.no (keeps _ false) _

theorem down_succ (x : ℕ) (u : x+1 < 2^m) :
    down.Run m p (x+1) 7 x true := by
  have z := positive_run (p := p) _ u
  rw [decide_eq_true (Nat.succ_pos x)] at z
  have pos : 0 < m := by
    by_contra! e
    rw [show m = 0 by omega,pow_zero] at u
    omega
  have l := ((with_one (p := p) (x+1) pos).seq (minus_run (x+1) 1 (by omega))).seq
    (keeps _ true)
  exact z.yes l _

variable {A : Type} [Layout A] {x y z : A} {f : Process A A} {b : Bool}

/-- Perform one decrement then call f if the count was nonzero.
Its result bit is ignored. -/
def round (f : Process A A) : Process (ℕ × A) (ℕ × A) :=
  (down.retain A).branch ((f.second ℕ).seq (keep _ true)) (keep _)

def iterate (f : Process A A) : Process (ℕ × A) A := f.round.loop.port Prod.snd

def Rounds (f : Process A A) (m : ℕ) (p : Bits) (i : ℕ) (x : A) (n : ℕ) (y : A) :=
  f.round.loop.Run m p (i,x) n (0,y) false

theorem empty (f : Process A A) (x : A) : f.Rounds m p 0 x 6 x :=
  ((down_zero.retain x).no (keeps _ false) _).last

theorem step (r : f.Run m p x n y b) (u : k+1 < 2^m) (s : f.Rounds m p k y j z) :
    f.Rounds m p (k+1) x (n+11+j) z := by
  have l := ((down_succ (p := p) k u).retain x).yes
    ((r.second k).seq (keeps _ true)) (keep _)
  exact (l.more s).bound (by omega)

theorem Rounds.result (r : f.Rounds m p k x n y) : f.iterate.Run m p (k,x) n y false :=
  Run.port r _ (fun _ => rfl)

end Gacs.Paper.Uniform.Process
