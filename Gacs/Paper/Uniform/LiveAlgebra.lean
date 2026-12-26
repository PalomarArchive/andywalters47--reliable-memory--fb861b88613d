module

public import Gacs.Paper.Uniform.LiveLiteral

/-! I → F. Assemble fixed-count banks with linear text and
bounded simultaneous stack occupancy. Neither the slot count
nor the number of literal occurrences depends on the level. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve Template
open scoped Classical
noncomputable section
variable {m d : ℕ} {f g : Sample → ℕ} {p q : Sample → Prop} {a b : Sample → Bool}

namespace Form
/-- Postfix execution reads the long tail first. -/
def append (x : Form m d f) (y : Form m (d+1) g) :
    Form m (d+1) (fun t => f t + g t) where
  value t := x.value t + y.value t
  code :=
    { term := .op 1 x.code.term y.code.term
      small := by rw [Expr.height]; exact max_le y.code.small (Nat.succ_le_succ x.code.small)
      names t := ⟨by decide,x.code.names t,y.code.names t⟩
      correct t := by rw [Expr.read,x.code.correct,y.code.correct]; rfl }
  right t h := by rw [x.right t h,y.right t h]

def scale (x : Form m d f) (y : Form m (d+1) g) :
    Form m (d+1) (fun t => f t * g t) where
  value t := x.value t * y.value t
  code :=
    { term := .op 3 x.code.term y.code.term
      small := by rw [Expr.height]; exact max_le y.code.small (Nat.succ_le_succ x.code.small)
      names t := ⟨by decide,x.code.names t,y.code.names t⟩
      correct t := by rw [Expr.read,x.code.correct,y.code.correct]; rfl }
  right t h := by rw [x.right t h,y.right t h]

def power (x : Form m d f) : (n : ℕ) → Form m (d+1) (fun t => (f t)^n)
  | 0 => (const 1).change (by simp)
  | n+1 => (x.scale (power x n)).change (by intro _ _; rw [pow_succ'])

def cons {z : Sample → ℕ} (x : Form m d f) (base : Form m d g) (y : Form m (d+1) z) :
    Form m (d+1) (fun t => f t + g t * z t) := append x (scale base y)

def fields {w : Sample → ℕ} (base : Form m d (fun t => 2^w t))
    (n : ℕ) (v : Sample → Fin n → ℕ) (c : ∀ i, Form m d (fun t => v t i)) :
    Form m (d+1) (fun t => Bus.packFields (w t) (v t)) := by
  induction n with
  | zero => exact (const 0).change (by simp [Bus.packFields])
  | succ n ih =>
    exact (cons (c 0) base (ih (fun t i => v t i.succ) (fun i => c i.succ))).change
      (by intro t _; rw [Bus.pack_next])

end Form

namespace Test
def adjust (x : Test m d p) (h : ∀ t, Shape m t → (p t ↔ q t)) : Test m d q :=
  Form.change x (fun t u => by rw [h t u])

def flip (x : Test m (d+1) p) : Test m (d+2) (fun t => ¬ p t) :=
  ((Form.const 1).sub x).change (by intro t _; split_ifs <;> simp_all)

def both (x : Test m d p) (y : Test m d q) : Test m (d+1) (fun t => p t ∧ q t) :=
  (Form.mul x y).change (by intro t _; split_ifs <;> simp_all)

def either (x : Test m (d+1) p) (y : Test m (d+1) q) : Test m (d+3) (fun t => p t ∨ q t) :=
  (Form.choose (p := p) x (Form.const 1) y).change (by intro t _; by_cases h : p t <;> simp [h])

def flag [DecidablePred p] (x : Test m d p) : Flag m d (fun t => decide (p t)) :=
  Form.change x (by intro t _; by_cases h : p t <;> simp [h])
end Test

namespace Flag
def bit (v : Bool) : Flag m (d+1) (fun _ => v) := Form.const v.toNat

def yes (x : Flag m d a) : Test m d (fun t => a t = true) :=
  Form.change x (by intro t _; cases h : a t <;> simp [h])

def neg (x : Flag m (d+1) a) : Flag m (d+2) (fun t => !(a t)) :=
  (Form.sub (Form.const 1) x).change (by intro t _; cases h : a t <;> simp [h])

def both (x : Flag m d a) (y : Flag m d b) : Flag m (d+1) (fun t => a t && b t) :=
  (Form.mul x y).change (by intro t _; cases u : a t <;> cases v : b t <;> simp [u,v])

def either (x : Flag m (d+1) a) (y : Flag m (d+1) b) :
    Flag m (d+3) (fun t => a t || b t) :=
  (Form.choose (p := fun t => a t = true) (yes x) (Form.const 1) y).change
    (by intro t _; cases u : a t <;> cases v : b t <;> simp [u,v])

def same (x : Flag m d a) (y : Flag m d b) : Test m (d+4) (fun t => a t = b t) :=
  Test.adjust (Form.eq x y) (by intro t _; cases a t <;> cases b t <;> decide)

def choose [DecidablePred p] (c : Test m d p) (x : Flag m d a) (y : Flag m d b) :
    Flag m (d+2) (fun t => if p t then a t else b t) :=
  (Form.choose (p := p) c x y).change (by intro t _; by_cases h : p t <;> simp [h])
end Flag

end
end Gacs.Paper.Uniform.Live
