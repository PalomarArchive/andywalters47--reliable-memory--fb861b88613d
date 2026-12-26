module

public import Gacs.Paper.Uniform.Witness

/-! I → Upper.emit. Literal finite branch tests, directions and
the eight kind values. A quantified direction compiles to the two
tests on the old triple. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve
open scoped Classical
noncomputable section

abbrev Gate (d : ℕ) (p : Sample → Prop) := Num d (fun x => if p x then 1 else 0)
abbrev Bit (d : ℕ) (v : Sample → Bool) := Num d (fun x => (v x).toNat)
abbrev Rank (d : ℕ) (v : Sample → Kind) := Num d (fun x => (v x).strength)

variable {d k : ℕ} {p q : Sample → Prop} {f g : Sample → ℕ} {a b : Sample → Bool}
  {u v : Sample → Kind}

def choose (c : Gate d p) (t : Num d f) (z : Num d g) [DecidablePred p] :
    Num (d+2) (fun x => if p x then f x else g x) :=
  (Num.test c t z).rename (by intro x; by_cases h : p x <;> simp [h])

def Gate.rewrite (a : Gate d p) (e : ∀ x, p x ↔ q x) : Gate d q :=
  Num.rename a (by intro x; rw [e x])

def Gate.pure (r : Prop) [Decidable r] : Gate (d+1) (fun _ => r) :=
  (Num.lit (if r then 1 else 0)).rename (by intro x; by_cases h : r <;> simp [h])

def Gate.neg (a : Gate (d+1) p) : Gate (d+2) (fun x => ¬p x) :=
  ((Num.lit 1).sub a).rename (by intro x; split_ifs <;> simp_all)

def Gate.and (a : Gate d p) (b : Gate d q) : Gate (d+1) (fun x => p x ∧ q x) :=
  (Num.mul a b).rename (by intro x; split_ifs <;> simp_all)

def Gate.or (a : Gate d p) (b : Gate d q) : Gate (d+2) (fun x => p x ∨ q x) :=
  (Num.test a a b).rename (by intro x; by_cases h : p x <;> simp [h])

def Gate.implies (a : Gate (d+1) p) (b : Gate (d+1) q) : Gate (d+3) (fun x => p x → q x) :=
  (Num.test a b (Num.lit 1)).rename (by intro x; by_cases h : p x <;> simp [h])

def Gate.either {r : Sample → Bool → Prop} (a : ∀ j, Gate d (fun x => r x j)) :
    Gate (d+2) (fun x => ∃ j, r x j) :=
  (Gate.or (a false) (a true)).rewrite (by intro x; simp [Bool.exists_bool])

def Gate.both {r : Sample → Bool → Prop} (a : ∀ j, Gate d (fun x => r x j)) :
    Gate (d+1) (fun x => ∀ j, r x j) :=
  (Gate.and (a false) (a true)).rewrite (by intro x; simp [Bool.forall_bool])

def Num.le (a : Num d f) (b : Num d g) : Gate (d+3) (fun x => f x ≤ g x) :=
  (Num.test (a.sub b) (Num.lit 0) (Num.lit 1)).rename
    (by intro x; split_ifs <;> omega)

def Num.lt (a : Num d f) (b : Num d g) : Gate (d+3) (fun x => f x < g x) :=
  (Num.test (b.sub a) (Num.lit 1) (Num.lit 0)).rename
    (by intro x; split_ifs <;> omega)

def Num.eq (a : Num d f) (b : Num d g) : Gate (d+4) (fun x => f x = g x) :=
  (Gate.and (a.le b) (b.le a)).rewrite (fun _ => le_antisymm_iff.symm)

def Bit.pure (t : Bool) : Bit (d+1) (fun _ => t) := Num.lit t.toNat
def Bit.yes (t : Bit d a) : Gate d (fun x => a x = true) :=
  Num.rename t (by intro x; cases h : a x <;> simp [h])

def Bit.no (t : Bit (d+1) a) : Gate (d+2) (fun x => a x = false) :=
  (Gate.neg t.yes).rewrite (by intro x; simp)

def Bit.ofGate [DecidablePred p] (t : Gate d p) : Bit d (fun x => decide (p x)) :=
  Num.rename t (by intro x; by_cases h : p x <;> simp [h])

def Bit.not (t : Bit (d+1) a) : Bit (d+2) (fun x => !(a x)) :=
  Num.rename (Bit.no t) (by intro x; cases h : a x <;> simp [h])

def Bit.and (l : Bit d a) (r : Bit d b) : Bit (d+1) (fun x => a x && b x) :=
  Num.rename (Gate.and l.yes r.yes) (by intro x; cases h : a x <;> cases k : b x <;> simp [h,k])

def Bit.or (l : Bit d a) (r : Bit d b) : Bit (d+2) (fun x => a x || b x) :=
  Num.rename (Gate.or l.yes r.yes) (by intro x; cases h : a x <;> cases k : b x <;> simp [h,k])

def Bit.eq (l : Bit d a) (r : Bit d b) : Gate (d+4) (fun x => a x = b x) :=
  (Num.eq l r).rewrite (by intro x; cases a x <;> cases b x <;> decide)

def Bit.ite [DecidablePred p] (c : Gate d p) (l : Bit d a) (r : Bit d b) :
    Bit (d+2) (fun x => if p x then a x else b x) :=
  (choose c l r).rename (by intro x; by_cases h : p x <;> simp [h])

def Rank.pure (t : Kind) : Rank (d+1) (fun _ => t) := Num.lit t.strength

def Rank.eq (l : Rank d u) (r : Rank d v) : Gate (d+4) (fun x => u x = v x) :=
  (Num.eq l r).rewrite (fun _ => ranking.1.eq_iff)

def Rank.live (l : Rank (d+1) u) : Gate (d+4) (fun x => (u x).live) :=
  (Num.lt (Num.lit 1) l).rewrite (fun _ => (ranking.2 _).symm)

def Rank.ite [DecidablePred p] (c : Gate d p) (l : Rank d u) (r : Rank d v) :
    Rank (d+2) (fun x => if p x then u x else v x) :=
  (choose c l r).rename (by intro x; by_cases h : p x <;> simp [h])

end
end Gacs.Paper.Uniform.Template
