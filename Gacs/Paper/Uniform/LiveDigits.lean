module

public import Gacs.Paper.Uniform.LiveSwitch
public import Gacs.Paper.Wide.Fields

/-! I → J. An explicit little-endian code for the variable
scalar registers. The only unbounded elementary field is a
natural number, reduced modulo its assigned bit width.
No enumeration of a level-dependent alphabet is used. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live

structure Digits (α : Type) where
  size : ℕ
  put : α → ℕ
  get : ℕ → α
  ok : α → Prop
  fits : ∀ x, put x < 2^size
  read : ∀ x, ok x → get (put x) = x
  valid : ∀ w, ok (get w)

namespace Digits
variable {α β : Type} (a : Digits α) (b : Digits β)

def bits (n : ℕ) : Digits ℕ where
  size := n
  put x := x % 2^n
  get x := x % 2^n
  ok x := x < 2^n
  fits x := Nat.mod_lt _ (by positivity)
  read x h := by simp [Nat.mod_eq_of_lt h]
  valid x := Nat.mod_lt _ (by positivity)

def flag : Digits Bool where
  size := 1
  put x := x.toNat
  get x := x%2 == 1
  ok _ := True
  fits x := by cases x <;> decide
  read x _ := by cases x <;> rfl
  valid _ := trivial

def both : Digits (α × β) where
  size := a.size + b.size
  put x := a.put x.1 + 2^a.size*b.put x.2
  get w := (a.get (w%2^a.size),b.get (w/2^a.size))
  ok x := a.ok x.1 ∧ b.ok x.2
  fits x := by rw [pow_add]; exact Bus.digit_fits (a.fits _) (b.fits _)
  read x h := by
    rw [Bus.low_digit (a.fits _),Bus.high_digit (a.fits _),a.read _ h.1,b.read _ h.2]
  valid _ := ⟨a.valid _,b.valid _⟩

def via (f : β → α) (g : α → β) (e : Function.LeftInverse g f)
    (back : Function.RightInverse g f := by intro x; rfl) : Digits β where
  size := a.size
  put x := a.put (f x)
  get w := g (a.get w)
  ok x := a.ok (f x)
  fits _ := a.fits _
  read x h := by rw [a.read _ h,e x]
  valid x := by rw [back (a.get x)]; exact a.valid _

def optional : Digits (Option α) where
  size := 1 + a.size
  put x := match x with | none => 0 | some z => 1+2*a.put z
  get w := if w%2 == 0 then none else some (a.get (w/2))
  ok x := ∀ z, x = some z → a.ok z
  fits x := by
    rw [pow_add]
    cases x with
    | none => exact (by change 0 < 2^1*2^a.size; positivity)
    | some z => exact Bus.digit_fits (by decide : 1 < 2) (a.fits z)
  read x h := by
    cases x with
    | none => rfl
    | some z =>
      rw [Bus.low_digit (by decide : 1 < 2),Bus.high_digit (by decide : 1 < 2),a.read z (h z rfl)]
      rfl
  valid x := by
    intro y e
    split at e
    · contradiction
    cases e
    exact a.valid _

def pair := (a.both a).via (fun f : Bool → α => (f false,f true))
  (fun p j => if j then p.2 else p.1) (by intro f; funext j; cases j <;> rfl)

def array (n : ℕ) : Digits (Fin n → α) where
  size := n*a.size
  put f := Bus.packFields a.size (fun i => a.put (f i))
  get w i := a.get (w / 2^(i.val*a.size) % 2^a.size)
  ok f := ∀ i, a.ok (f i)
  fits f := by
    induction n with
    | zero => simp [Bus.packFields]
    | succ n ih =>
      have p := ih (fun i => f i.succ)
      rw [Bus.pack_next,Nat.succ_mul,add_comm (_*a.size) a.size,pow_add]
      exact Bus.digit_fits (a.fits _) p
  read f h := by
    funext i
    suffices e : Bus.packFields a.size (fun i => a.put (f i)) /
        2^(i.val*a.size) % 2^a.size = a.put (f i) by rw [e,a.read _ (h i)]
    clear h
    induction n with
    | zero => exact Fin.elim0 i
    | succ n ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Bus.pack_next,Fin.val_zero,zero_mul,pow_zero,Nat.div_one,Bus.low_digit (a.fits _)]
      rw [Bus.pack_next,Fin.val_succ,Nat.succ_mul,add_comm (_*a.size) a.size,pow_add,
        ← Nat.div_div_eq_div_mul,Bus.high_digit (a.fits _)]
      exact ih (fun r => f r.succ) j
  valid x _ := a.valid _

end Digits
end Gacs.Paper.Uniform.Live
