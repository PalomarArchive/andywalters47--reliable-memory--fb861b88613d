module

public import Gacs.Paper.Uniform.LiveLegQuiet

/-! §19.11. Both the direct and buffered routes exclude the
two shared narrow destinations when their physical endpoint
does. This also covers a reversed unload and both bands. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve
open scoped Classical
noncomputable section

namespace Proc


def saved (j : ℕ) := j = 8 ∨ j = 108
def free (p : Place) := ∀ j, saved j → p ≠ .bank j
def safe (r : Option Leg) := ∀ j, saved j → avoids r j

theorem tag {b : ℕ} (l : b ≠ 4) (h : b ≠ 54) (t : Bool) : free (.bank (Slot.box b t)) := by
  intro j g k
  have := Place.bank.inj k
  unfold Slot.box at this; unfold saved at g
  cases t <;> simp only [Bool.toNat_true,Bool.toNat_false] at this <;> omega

theorem stack (w : ℕ) : free (.stack w) := by intro j _ e;cases e

theorem empty : safe none := by intro _ _ _ e;cases e

theorem path (c : Copy) (s : Level) (t : ℕ) (g : free c.dst.place) :
    safe (c.run s t) := by
  have ok (a : Copy) {b : Bool} (e : c.route s.Q b = some a) : free a.dst.place := by
    unfold Copy.route at e
    split at e
    · split at e
      · contradiction
      cases e;exact g
    dsimp only at e
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Option.some.injEq] at e
    · subst a; exact tag (by decide) (by decide) _
    subst a;exact g
  rw [Copy.run]
  split
  · exact empty
  intro j u k r
  obtain ⟨a,e,eq⟩ := Option.map_eq_some_iff.mp r
  subst k
  have inner : j ≠ a.inner ∧ j ≠ a.inner+1 := by
    unfold Copy.inner Slot.inner Slot.box
    unfold saved at u
    cases a.travel <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega
  exact ⟨inner.1,inner.2,ok a e _ u⟩

theorem single (s : Level) (a b x y n t : ℕ) (e : free (.bank b)) :
    safe (transferOne s a b x y n t) := path _ _ _ e

theorem double (s : Level) (a b x y n t : ℕ) (l : b ≠ 4) (h : b ≠ 54) :
    safe (transferPair s a b x y n t) :=
  single _ _ _ _ _ _ _ (tag l h _)

theorem bulk (s : Level) (i b x t : ℕ) (back : Bool) (l : b ≠ 4) (h : b ≠ 54)
    (plain : Bool := false) :
    safe (spread s i b x t back plain) := by
  unfold spread
  dsimp only
  split
  · exact empty
  apply path
  cases back <;> simp only [Bool.false_eq_true,ite_false,ite_true,Copy.reverse,unload] <;> split
  · exact tag l h _
  · exact tag l h _
  · exact stack _
  exact tag (by decide) (by decide) _

end Proc

end
end Gacs.Paper.Uniform.Live.Systematic
