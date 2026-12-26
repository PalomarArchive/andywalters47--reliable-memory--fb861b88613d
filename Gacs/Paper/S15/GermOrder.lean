module

public import Gacs.Paper.S15.Offers

/-! Actual letter test for a germ animation
in the p.150 case. The test requires exactly
the projected 14.16 action and assigned child
fields before any parent is selected. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level} {S D : Type}

def expands (u : Input (Actor s)) (x : Cell s) :=
  ∃ j i, germOrder u j ∧ (u.side j).kind = .germ ∧
    (u.side j).addr.val = (i : Address s).val + sign j ∧
    x = animate u.center.toCell (u.side j).toCell .germ i

/-- Every issued expansion with the actual
address, age and color assignment can explain
its result in the sense of D14.5. -/
theorem expansion_explains {u : Input (Actor s)} {x : Cell s}
    (e : expands u x) : ∃ j, explains u x (germCall u) j := by
  obtain ⟨j,i,⟨c,d⟩,a,b,rfl⟩ := e
  have t : compatible (u.side j).toCell j .germ := by
    simp [compatible,Kind.live,a]
  exact ⟨j,c,d,b,t,rfl⟩

variable (A : Scene s S D) {x : ℤ} {n : ℕ}

def germWrites :=
  ∀ (w : Config ℤ S) y z,
    Ten.produced A.M.L A.M.Tr (Ten.neighborhood A.M.L A.M.B w y) z →
    (A.F (w y)).kind = .latent → (A.F z).kind = .germ →
      (A.F z).toHead = germ (A.F (w y)).toHead ∨
      expands (view A.M.L A.F A.M.B w y) (A.F z).toCell

def scan (y : ℤ) (m : ℕ) := view A.M.L A.F A.M.B (atTime A.h m) y

/-- At clean grid dates the extra germ
case left over by the literal scan is an
actual local expansion if the table implements
the two specified ways of entering germ life. -/
theorem germ_production (g : Grid A) (r : germWrites A)
    (p : producedRow A x n) (b : grown A (tick x (n+1))) :
    expands (scan A x n) (atCell A (tick x (n+1))) := by
  obtain ⟨⟨k,z,l,d⟩,h⟩ := b
  have f := left_unique l (old_row A g (x := x) (n := n))
  subst z
  exact (r (atTime A.h n) x _ p d k).resolve_left (fun t => h ⟨_,l,d,t⟩)

/-- In any competing explanation the
donor actually occupied the adjacent site.
A correctly propagated wish at that site
therefore supplies the direction test. -/
theorem directed_explanation (g : Grid A)
    (w : ∀ y, |y-x| ≤ 1 → authored A y n)
    {i : Cell s} {j : Bool}
    (e : explains (scan A x n) i (germCall (scan A x n)) j) :
    commissioned (scan A x n) j := by
  have d := (explained _ _ _ _ e).2.2.2.2.2.1
  let y := Ten.shift x j A.M.B
  have v : |y-x| ≤ 1 := by unfold y; rw [g.width]; cases j <;> simp [Ten.shift]
  have a : (scan A x n).side j = A.F (A.h y n) := (location _ _ d).2.2
  have f : ((scan A x n).side j).kind = .germ :=
    e.2.2.2.1.2.2.1.mp e.1.1
  have u := e.1.2.2
  unfold commissioned
  rw [a] at f u ⊢
  exact w _ v f _ u

end
end Gacs.Paper.Fifteen
