module

public import Gacs.Paper.S14.Info

/-! Algorithms 14.7–14.10 as printed. Direction j
points from the donor to its target. The Age window
decides which kind Ext denotes. The delay on a call
of Grow.passive belongs to that call, with the body's
tests evaluated when due. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)

variable {s : Level} (u : Input (Actor s)) (j : Bool)

def ext (g j : Bool) := if g then Kind.growth j else Kind.channel j

def advancing :=
  interior u (!j) ∧
  ((u.center.kind.extension j ∧ ¬endCell j u.center.toHead) ∨
    (u.center.addr.val = endAddr s j ∧ u.center.kind = .member))

def activeOffer (g : Bool) : Option Kind :=
  if advancing u j then some (ext g j)
  else if u.center.kind ≠ .germ then some .latent else none

def passiveTest (g : Bool) :=
  nonGermLess u (!j) ∧ (u.side (!j)).wish j = ext g j

def taking (g : Bool) :=
  if g then growth s u.center.age.val ∧ u.center.growing j = true
  else extension s u.center.age.val ∧ u.center.kind ≠ .germ

def accepting (g : Bool) :=
  u.center.kind = .latent ∧
    (if g then growth s (u.side (!j)).age.val ∧ (u.side (!j)).growing j = true
    else extension s (u.side (!j)).age.val)

def passive (g : Bool) :=
  accepting u j g ∧ (g = true → ¬taking u j g)

def active (g : Bool) :=
  taking u j g ∧ (g = false → ¬accepting u j g)

def propose (g : Bool) : Option Kind :=
  if active u j g then activeOffer u j g else none

def passiveOrder (g : Bool) (w : Counter p₃) : AdaptAction × Counter p₃ :=
  let r := waitStep (decide (passive u j g)) w
  (if r.1 ∧ passiveTest u j g then adapt u (!j) else .none,r.2)

/-- Extend tests its passive branch first. Grow
tests the active condition first, even on a latent
cell with a set Growing bit. -/
theorem priorities :
    (passive u j false ↔ accepting u j false) ∧
    (active u j false ↔ taking u j false ∧ ¬accepting u j false) ∧
    (active u j true ↔ taking u j true) ∧
    (passive u j true ↔ accepting u j true ∧ ¬taking u j true) := by
  simp [passive,active]

/-- A channel or growth offer is issued exactly
on an active call with the backing and head tests of
14.7. It uses the true depth test, not the old Depth. -/
theorem offers (g : Bool) :
    propose u j g = some (ext g j) ↔ active u j g ∧ advancing u j := by
  have f : Kind.latent ≠ ext g j := by cases g <;> simp [ext]
  unfold propose activeOffer
  split_ifs <;> simp_all

/-- With the recovery convention of §12, the exact
instant of Adapt is a passive invocation with one
tick left whose observed (14.1) and offer tests pass. -/
theorem called (g : Bool) (w : Counter p₃) :
    (passiveOrder u j g w).1 =
      if passive u j g ∧ w.val = 1 ∧ passiveTest u j g then adapt u (!j) else .none := by
  by_cases a : passive u j g
  · simp [passiveOrder,a,fires]
  · simp [passiveOrder,a,waitStep]

/-- A live obstacle cannot receive any Adapt call
from these two algorithms, even if every donor field,
the comparison and the timer favor its replacement. -/
theorem untreated (l : u.center.kind.live) (g : Bool) (w : Counter p₃) :
    (passiveOrder u j g w).1 = .none := by
  simp [called,passive,accepting,l.2]

/-- Even with malformed center state, neither
Extend nor Grow ever reaches the Die branch of Adapt. -/
theorem no_die (g : Bool) (w : Counter p₃) :
    (passiveOrder u j g w).1 ≠ .die := by
  rw [called]
  split
  · rename_i h
    have a := h.1.1.1
    simp [adapt,a]
    split_ifs <;> simp
  · simp

/-- An actual animation by either branch forces
the child to be latent before the read, identifies the
donor's requested kind, and passes its Dying guard. -/
theorem grow_iff (g : Bool) (w : Counter p₃) :
    (passiveOrder u j g w).1 = .animate ↔
    passive u j g ∧ w.val = 1 ∧ nonGermLess u (!j) ∧
      (u.side (!j)).wish j = ext g j ∧ permit u (!j) ∧ u.adjacent (!j) := by
  rw [called]
  split
  · rename_i h
    simp [animate_iff,h.1.1.1,h.1,h.2.1,h.2.2.1,h.2.2.2]
  · rename_i h
    exact iff_of_false (by simp)
      (fun k => h ⟨k.1,k.2.1,k.2.2.1,k.2.2.2.1⟩)

end
end Gacs.Paper.Fourteen
