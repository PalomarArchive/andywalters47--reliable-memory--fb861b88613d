module

public import Gacs.Paper.Lift21.Sustained
public import Gacs.Paper.Time19.DayGuard
public import Gacs.Paper.Time19.GrowthGoal
public import Gacs.Paper.Time19.ShiftTail

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section


namespace Pressure
open Control
open Ten (Input)

variable {s : Level}

/-- Size L has at least two digits in base 4 more than a (`dwarfed` with a size instead of a record). -/
def dwarf (L : ℕ) (a : Sprout s) :=
  0 < a.size.val ∧ sizeRank a.size.val + 1 < sizeRank L

/-- One of the two opponents at the passive cell, for the contest by digits in base 4. Fewer digits
lose in any case, as many digits lose if the bit is down. A much smaller one also loses near its count. -/
def lower (_r : Bool) (L : ℕ) (a _b : Sprout s) :=
  a.kind.strength < Kind.germ.strength ∨
    a.kind = .germ ∧ (dwarf L a ∨ offCount a ∧
      (sizeRank a.size.val < sizeRank L ∨
        (sizeRank a.size.val ≤ sizeRank L ∧ a.dominant = false)))

structure Backed (i : Input (Control.S s)) (r : Bool) (L : ℕ) : Prop where
  reserve : 10*(i.side r).2.sprout.age.val + (s.plan.R+230)*(i.side r).2.sprout.size.val <
    10*(i.side r).2.sprout.stageEnd.val
  donor : (i.side r).2.kind = .germ
  large : L ≤ (i.side r).2.sprout.size.val
  winning : (i.side r).2.sprout.dominant = true
  grows : gGrowing (i.side r).2.sprout.toCell
  room : germEnd s false < (i.side r).2.sprout.addr.val ∧
    (i.side r).2.sprout.addr.val < germEnd s true
  meet : i.adjacent r = true
  wish : (i.side r).2.sprout.wish (!r) = .germ
  creating : (i.side r).2.core.val.creating (!r) = true
  lives : (i.side r).2.death.dying = false
  ink : (i.side r).2.raise = (i.side r).2.core.val.color
  tone : i.center.2.core.val.color = (i.side r).2.core.val.color
  flank : lower r L (i.side (!r)).2.sprout (i.side r).2.sprout
  orders : ∀ u, (i.side u).2.sprout.wish (!u) = .latent ∨
    (i.side u).2.sprout.wish (!u) = .germ
  atGerm : i.center.2.kind = .germ →
    i.center.2.sprout.age.val < s.U-1 ∧
    (10*i.center.2.sprout.age.val + shiftCost i.center.2.sprout <
      10*i.center.2.sprout.stageEnd.val ∨ dwarf L i.center.2.sprout) ∧
    ((i.center.2.sprout.color = (i.side r).2.sprout.color ∧ i.center.2.sprout.size.val < 5*s.Q) ∧
      (i.side r).2.sprout.addr.val ≠ i.center.2.sprout.addr.val + sign r) ∧
    lower r L i.center.2.sprout (i.side r).2.sprout

variable {p : Design} {δ : ℝ} (j : Stage p δ) (y : ℤ)

def sight (u : Time) :=
  j.take (Fourteen.ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.h u) y))

def entry (r : Bool) (u v : Time) :=
  let i := sight j y u
  i.center.2.kind = .latent ∧
  ∃ addr : Address j.s, (i.side r).2.core.val.addr.val = addr.val + sign r ∧
    (i.side r).2.kind = .germ ∧
    (j.data y v).core.val = animate i.center.2.core.val (i.side r).2.core.val .germ addr ∧
    siblings (j.data y v).core.val (i.side r).2.core.val r

def won (r : Bool) (a b : Time) := ∃ u v, a < u ∧ u < v ∧ v ≤ b ∧ entry j y r u v

structure Window (r : Bool) (L : ℕ) (a b : Time) : Prop where
  start : switch j.h y a
  kind : (j.data y a).kind = .germ ∨ (j.data y a).kind = .latent
  span : a + responseCalls*j.s.high ≤ b
  stop : b ≤ byFinish p.plan j.n + 3*j.s.high
  reads : ∀ t, a < t → t < b → ¬won j y r a t → Backed (sight j y t) r L

/-- §§14.16, 21.11, at the actual masked read. -/
def Take : Prop :=
  ∀ (p : Design) (δ : ℝ) (j : Stage p δ) x y r L a b,
    LocalInput j.trial p.orbit j.n x j.w → inner p.plan j.n x y →
    Window j y r L a b → won j y r a b

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
