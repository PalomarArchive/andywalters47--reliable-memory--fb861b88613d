module

public import Gacs.Paper.Time19.PressureAnchors

/-! Identify the two centers at a contested edge before reserving
Dominant calls. The third address is needed when a third
singleton, where the far-side comparison can see an unrelated germ. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Lift21
open scoped Classical Control
noncomputable section

structure Duel (f : Layout) (n : ℕ) (x : ℤ) where
  c : Bool → ℤ
  three : Bool
  gap : (B f.R n:ℤ) ≤ |c false - c true|
  centers : ∀ b, inner f n x (c b)
  observer : ℤ
  apart : ∀ b, (B f.R n:ℤ) ≤ |observer-c b|
  extra : three = true → inner f n x observer

namespace Duel
variable {f : Layout} {n : ℕ} {x : ℤ} (d : Duel f n x)

/-- none is the neighbor on the other side of the recipient. -/
def place : Option Bool → ℤ
  | some b => d.c b
  | none => d.observer

def enabled (r : Option Bool) := r ≠ none ∨ d.three = true

theorem safe {r : Option Bool} (e : d.enabled r) : inner f n x (d.place r) := by
  cases r with
  | some b => exact d.centers b
  | none => exact d.extra (e.resolve_left (not_not.mpr rfl))

theorem distant {r s : Option Bool} (u : r ≠ s) :
    (B f.R n:ℤ) ≤ |d.place r-d.place s| := by
  have b := le_abs.mp d.gap
  apply le_abs.mpr
  match r,s with
  | none,none => contradiction
  | none,some b => exact le_abs.mp (d.apart b)
  | some b,none =>
    rw [show d.place (some b) = d.c b from rfl,show d.place none = d.observer from rfl]
    have bound := le_abs.mp (d.apart b)
    omega
  | some false,some true | some true,some false => simp only [place];omega
  | some false,some false | some true,some true => contradiction
end Duel

namespace Pressure
def baseSite (f : Layout) (n : ℕ) (x : ℤ) (west : Bool) :=
  if west then x-39*big f n else x+40*big f n

def lit (p : Design) (n : ℕ) (w : Sample p.base) (c : ℤ) (s : Strong.Word 1) :=
  ∀ y, |y-c| ≤ 39*big p.plan n →
    germBlue (shown p.orbit) w s n (SelfOrg.start p.plan n) y

def station (p : Design) (n : ℕ) (x : ℤ) (w : Sample p.base) :=
  baseSite p.plan n x (decide (∃ s, lit p n w (baseSite p.plan n x true) s))

def SeenStation : Prop :=
  ∀ (p : Design) n x (w v : Sample p.base) t, SeenThrough p n x w v t →
    SelfOrg.start p.plan n + 6*H p.plan n ≤ t → station p n x w = station p n x v

def SeenPick : Prop :=
  ∀ (p : Design) n x (w v : Sample p.base) t u, SeenThrough p n x w v t →
    u + 6*H p.plan n ≤ t → ∀ y,
      Anchor.pick p n w (station p n x w) u y ↔ Anchor.pick p n v (station p n x w) u y

end Pressure

variable (p : Design) (n : ℕ) (x : ℤ) (w : Sample p.base)

def centered (u : ℤ) (t : Time) :=
  let a := p.germ n (p.history n w u t)
  u + (Twelve.center (p.lev n) - a.addr.val) * B p.plan.R n

def outsider (u : ℤ) (t : Time) :=
  let a := p.germ n (p.history n w u t)
  a.kind = .germ ∧ a.addr.val = Twelve.center (p.lev n) ∧ a.size.val = 1

def within (f : Layout) (n : ℕ) (a b : ℤ) :=
  (B f.R n:ℤ) ≤ |a-b| ∧ |a-b| < 2*(B f.R n:ℤ)

def thirdAt (k : ℕ) (a b y : ℤ) :=
  inner p.plan n x y ∧ within p.plan n b y ∧
    ((a < b ∧ b < y) ∨ (y < b ∧ b < a)) ∧ outsider p n w y k

/-- §14.16 also tests the occupant beyond a weak intermediary.
In a row of size-two germs spaced every three pitches, it is this
second comparison that determines whether the intervening singleton yields. -/
def faceAt (z : Visit) (k : ℕ) (a b : ℤ) :=
  within p.plan n a b ∨ ∃ m, inner p.plan n x m ∧ within p.plan n a m ∧
    within p.plan n m b ∧ |a-b| = |a-m|+|m-b| ∧
    (p.germ n (p.history n w m k)).kind = .germ ∧
    5*size p n w ⟨m,k⟩ < 4*size p n w z

def measured (k : ℕ) (c a b : ℤ) :=
  let f := (p.germ n (p.history n w c k)).ends
  let r := decide (a < b)
  (f r).val = (p.germ n (p.history n w a k)).addr.val ∧ shorter f = r

/-- The challenger is the current end of the visited germ on
the side toward which it is trying to grow. The other end can be
separated by a sub-body gap. -/
structure Contact (z : Visit) (k : ℕ) (d : Duel p.plan n x)
    (a b : ℤ) : Prop where
  first : z.date ≤ k
  started : SelfOrg.start p.plan n ≤ k
  aSafe : inner p.plan n x a
  bSafe : inner p.plan n x b
  origin : 2 ≤ size p n w z → d.c false = centered p n w z.site z.date
  localOne : size p n w z = 1 → z.date + 1 ≤ k ∧
    |a-Pressure.station p n x w| ≤ 5*big p.plan n ∧
      outsider p n w a k ∧ outsider p n w b k
  head : d.c false = centered p n w a k
  rival : d.c true = centered p n w b k
  distance : faceAt p n x w z k a b
  challenge : Control.germWants (p.germ n (p.history n w a k)) (decide (a < b))
  counted : measured p n w k (d.c false) a b
  receiver : (p.germ n (p.history n w b k)).kind = .germ
  comparable : 4 * size p n w z ≤ 5 * size p n w ⟨b,k⟩ ∧
      4 * size p n w ⟨b,k⟩ ≤ 5 * size p n w z
  singleton : d.three = true ↔ outsider p n w a k ∧ outsider p n w b k ∧
      ∃ y, thirdAt p n x w k a b y
  chosenThird : d.three = true → thirdAt p n x w k a b d.observer

  anchor : size p n w z = 1 → d.three = true ∧ a < b ∧
    Pressure.Anchor.pick p n w (Pressure.station p n x w) z.date a

def meet (z : Visit) (k : ℕ) (d : Duel p.plan n x) :=
  ∃ a b, Contact p n x w z k d a b

end
end Gacs.Paper.Frontier.Time19.Chase
