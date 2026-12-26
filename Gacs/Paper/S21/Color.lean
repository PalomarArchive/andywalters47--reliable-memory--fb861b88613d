module

public import Gacs.Paper.S21.Charges

/-! Consumer B, D21.2 and 21.6 on the
integer line. Use one fixed color of
variant 1. A tile is an arbitrary run
of B sites. The blue condition applies to
every intersecting cell throughout Jₜ. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

open Strong (Word read)

structure Paint where
  color : Word 1
  colony : Bool

structure Image (b : Bottom) where
  col : Word (b.q+1) → Bool
  asleep : ∀ j ∈ b.latent, col j = false
  upper : ℕ → Sample b → ℤ → Time → Option Paint

variable {b : Bottom} (u : Image b)

def see : ℕ → Sample b → ℤ → Time → Option Paint
  | 0, w, x, t =>
    let z := Ten.mark b.tr w x t
    if z.2 then none else some ⟨read b.color z.1,u.col z.1⟩
  | n+1,w,x,t => u.upper n w x t

def recent (f : Layout) (n : ℕ) (t r : Time) :=
  r ≤ t ∧ t < r+(Twelve.span₀+2:Time)*upper f.R n

def across (f : Layout) (n : ℕ) (x y : ℤ) :=
  |y-x| < B f.R n

def blue (w : Sample b) (s : Word 1) (n : ℕ) (t : Time) (x : ℤ) :=
  (∃ y d, |y-x| < 3*(B b.plan.R n:ℤ) ∧ see u n w y t = some d) ∧
  (∃ y r d, across b.plan n x y ∧ recent b.plan n t r ∧ see u n w y r = some d) ∧
  ∀ y r d, across b.plan n x y → recent b.plan n t r → see u n w y r = some d →
    d.color = s

def germBlue (w : Sample b) (s : Word 1) (n : ℕ) (t : Time) (x : ℤ) :=
  blue u w s n t x ∧
  ∀ y d, across b.plan n x y → see u n w y t = some d → d.colony = false

def whole (w : Sample b) (s : Word 1) (n : ℕ) (t : Time) (a : ℤ) :=
  ∀ y, a ≤ y → y+(B b.plan.R n:ℤ) ≤ a+C₁*(B b.plan.R n:ℤ) →
    germBlue u w s n t y

def strip (w : Sample b) (s : Word 1) (n : ℕ) (t : Time) (x : ℤ) (r : ℕ) :=
  ∀ y, |y-x| ≤ (r:ℤ)*B b.plan.R n → blue u w s n t y

/-- On the first level with the
prescribed constant start the entire
line is germ-level in this color. The
time window is clipped at zero. -/
theorem initial_blue {w : Sample b} {s : Word 1} (h : w 0 = fun _ => b.init s)
    (a : ℤ) : whole u w s 0 0 a := by
  let z := Paint.mk s false
  have m (x : ℤ) : see u 0 w x 0 = some z := by
    simp [see,Ten.mark,hold,Ten.rows,h,b.initial,u.asleep _ (b.sleeps s),z]
  intro y _ _
  refine ⟨⟨⟨y,z,by simp [B],m y⟩,⟨y,0,z,by simp [across,B],?_,m y⟩,?_⟩,?_⟩
  · norm_num [recent,upper,Twelve.span₀]
  · intro x t d _ i e
    have r := le_antisymm i.1 (show 0 ≤ t from zero_le)
    rw [r,m,Option.some.injEq] at e
    subst d
    rfl
  intro x d _ e
  rw [m,Option.some.injEq] at e
  subst d
  rfl

/-- A blue bottom tile with its
current deterministic update correct
has exactly the requested output bit. -/
theorem bottom_read {w : Sample b} {s : Word 1} {t : ℕ} {x : ℤ}
    (h : blue u w s 0 t x) (z : Ten.point x t ∉ scars b 0 w) :
    read b.color (w t x) = s := by
  have a : (Ten.mark b.tr w x t).2 ≠ true :=
    (Ten.damage_iff (Ten.base b.q).bad (Ten.mark b.tr w) x t).not.mp z
  let j := (Ten.mark b.tr w x t).1
  let k := Paint.mk (read b.color j) (u.col j)
  have g : see u 0 w x t = some k := by rw [see]; simp only [a]; rfl
  have p : read b.color j = s := h.2.2 x t k (by simp [across,B])
    (by norm_num [recent,upper,Twelve.span₀]) g
  simpa only [j,Ten.keep_time,hold,Nat.floor_natCast] using p

end
end Gacs.Paper.SelfOrg
