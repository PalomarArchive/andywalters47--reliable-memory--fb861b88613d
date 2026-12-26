module

public import Gacs.Paper.S21.Cover

/-! Consumer B, the two deterministic
inputs of the §21.4 calculation. The first
charges two bodies per sixth of a period, including births.
The second uses 21.8 with one upper period.
Six earlier and three later periods pay
for §10.16 guards around actual switches,
including two pre-loss dwells at the issuer.
Their proofs require the actual colony
simulation and color dynamics. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

open Strong (Word)
variable {b : Bottom} (u : Image b) (w : Sample b) (s : Word 1) (n : ℕ)

def quiet (w : Sample b) (n : ℕ) (x : ℤ) (t : ℕ) (D : ℤ) (T : ℕ) :=
  ∀ y, 2*|y-x| ≤ D → ∀ r : Time, r ≤ t → (t:Time) < r+(T:Time) →
    Ten.point y r ∉ scars b n w

/-- The terminal cone already funds eleven extra widths. Reserve nine
for the loss, its attacker within 4B, and every wide §10 guard
on that attacker. Two remain for the tile translation. -/
def reach (f : Layout) (n h : ℕ) : ℤ := (12*h+9:ℤ)*B f.R n

def lasts := ∀ (x : ℤ) (a t h : ℕ), (n = 0 ∨ upper b.plan.R n ≤ a) → a < t → t ≤ a+h*upper b.plan.R n →
  quiet w n x (t+3*upper b.plan.R n) (2*reach b.plan n h) ((h+Twelve.span₀+11)*upper b.plan.R n) →
  (∀ y, |y-x| ≤ reach b.plan n h → blue u w s n a y) →
    blue u w s n t x

def trickleReach (f : Layout) (n : ℕ) : ℤ :=
  3*(B f.R (n+1):ℤ)+4*B f.R n

/-- Full width of the region whose upper color is known at the start of a transfer. -/
def field (f : Layout) (n : ℕ) : ℤ := 5400*(B f.R (n+1):ℤ)

def descends := ∀ (x : ℤ) (a : ℕ), 5*upper b.plan.R (n+1) ≤ a →
  quiet w n x (a+stay*upper b.plan.R (n+1)+6*upper b.plan.R (n+1)) (field b.plan n)
    ((stay+Twelve.span₀+24)*upper b.plan.R (n+1)) →
  (∀ y, 2*|y-x| ≤ field b.plan n → blue u w s (n+1) a y) →
    blue u w s n (a+stay*upper b.plan.R (n+1):ℕ) x

def ColorLaws := ∀ i j, lasts u w j i ∧ descends u w j i

/-- Moving the queried lower site by
up to two body lengths still leaves every
test for its upper color inside the fixed
radius of the next strip. -/
theorem next_fit (f : Layout) {x y z : ℤ} (a : |y-x| ≤ (girth:ℤ)*(B f.R n:ℤ))
    (g : 2*|z-y| ≤ field f n) : |z-x| ≤ (girth:ℤ)*(B f.R (n+1):ℤ) := by
  have m : 23*B f.R n ≤ B f.R (n+1) := (step f.large n).bigW
  unfold field at g
  have := abs_sub_le z y x
  norm_num [girth] at a ⊢
  omega

/-- In the final interval the extra
space for the queried tile and both
neighbors is paid before applying the
lasting-color implication. -/
theorem top_fit (f : Layout) {x y z : ℤ} (a : |y-x| ≤ (girth:ℤ)*(B f.R n:ℤ))
    (g : |z-y| ≤ reach f n ((C₂+stay)*hiFactor f.R n)) :
    |z-x| ≤ (wide f n:ℤ) * B f.R n := by
  have t : (wide f n:ℤ)*B f.R n =
      reach f n ((C₂+stay)*hiFactor f.R n) + (girth:ℤ)*B f.R n := by
    unfold wide reach
    push_cast
    ring
  rw [t]
  have := abs_sub_le z y x
  omega

end
end Gacs.Paper.SelfOrg
