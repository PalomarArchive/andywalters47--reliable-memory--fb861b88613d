module

public import Gacs.Paper.S15.Address

/-! Determine which way the printed calls
can move a path. At a crossing, distance
from the originating center is different
from distance from the new colony center. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {p q : Event} {j : Bool}

def explainedCaller (p q : Event) (j : Bool) :=
  (∃ u w, repairActors u = readingAt A p q ∧ healAction u j w = .animate) ∨
  ∃ g w, (passiveOrder (readingAt A p q) (!j) g w).1 = .animate ∧
    (atCell A q).kind = ext g (!j) ∧ valid (atCell A q)

def actualCall (p q : Event) :=
  (∀ j, animationRead A p q j → explainedCaller A p q j) ∧
  (germStep A p q → directedWishes (A.F (letter A p)))

def outwardMove (i k : Event) :=
  (addrAt A i ≤ center s ∧ addrAt A k = addrAt A i-1) ∨
  (center s ≤ addrAt A i ∧ addrAt A k = addrAt A i+1)

/-- Under the validity check, a child
marked as the expansion in the indicated
direction is beyond the parent on the same
side of the originating center. -/
theorem arm_out {g : Bool} (d : fromSite A p q j)
    (x : (atCell A q).kind = ext g (!j)) (v : valid (atCell A q)) : outwardMove A p q := by
  have e : (atCell A q).kind.extension (!j) := by
    rw [x]
    cases g <;> simp [Kind.extension,ext]
  have a := (side_of_extension v e).1
  have k := (stages s).1
  have t := d.2
  change arm s (!j) (addrAt A q) at a
  cases j <;> simp [outwardMove,center,arm,sign] at t a ⊢ <;> omega

/-- Both 14.20 and 14.9–10 propagate
away from the originating center in the
forward reading, including when the child
is the first point of a new colony. -/
theorem non_germ_out (a : actualCall A p q) (h : parental A p q) : outwardMove A p q := by
  obtain ⟨_,_,j,k⟩ := h
  obtain ⟨d,v⟩ := from_explanation A k.1 k.2.2.2.2.1
  rcases a.1 j k with ⟨u,w,f,t⟩|⟨_,_,_,m,n⟩
  · have g := ((heal_animates u j w).mp t).2.2.1.2.2.2.2.2.1
    have b : towards j ((repairActors u).side j).toCell := g
    rw [f,v] at b
    change towards j (atCell A p) at b
    have e := d.2
    cases j <;> simp [towards,sign,outwardMove,addrAt] at b e ⊢ <;> omega
  exact arm_out A d m n

/-- The same holds for the 14.14–16
germ call when its stored wish has the
direction of the issuing rule. -/
theorem germ_out (a : actualCall A p q) (h : germStep A p q) : outwardMove A p q := by
  have b := a.2 h (germ_data A h).2.2.1
  obtain ⟨_,_,j,k⟩ := h
  have l := k.2.2.2.1
  obtain ⟨d,v⟩ := from_explanation A k.1 l
  have r : ((readingAt A p q).side j).wish (!j) = .germ := l.1.2.2
  rw [v] at r
  have t : (!j) = decide (center s < addrAt A p) := b (!j) r
  have e := d.2
  cases j <;> simp [outwardMove,sign] at t e ⊢ <;> omega

end
end Gacs.Paper.Fifteen
