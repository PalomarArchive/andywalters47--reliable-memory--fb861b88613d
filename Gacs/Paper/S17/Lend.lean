module

public import Gacs.Paper.S17.Brace
public import Gacs.Paper.S17.RepairInterval

/-! 17.2 → Backing. Watch-depth counts only through a rear neighbour that is not dying.
A member tested and braced on both sides clears its own death announcement at every
read, so from the second upper period on it lends its depth. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol near)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y w : ℤ} {j : Bool}
    {a b t : Time}

/-- A tested member whose two sides are each a linked member or the colony end
is braced. -/
theorem braced_of_links (g : Ground A) (r : guard A.M A.h y b true)
    (h : ∀ j, (Gap15.neighborsAt A y j b ∧ member A (near A y j) b) ∨
      endCell j (A.F (A.h y b)).toHead) : braced (neighborsAt A y b) :=
  fun j => (h j).elim (fun p => .inl (sibling_support g r p.1 p.2)) (fun e => .inr e)

/-- A member which is tested and braced at every date of an interval has, from the
second upper period on, cancelled any death announcement. -/
theorem awake_of_braced {m : Gap15.DieTable A} (life : LifeRules A m) (g : Ground A)
    (hold : ∀ c, a ≤ c → c ≤ t →
      member A y c ∧ guard A.M A.h y c true ∧ braced (neighborsAt A y c))
    (l : a+2*A.M.P.upper ≤ b) (e : b ≤ t) :
    (A.F (A.h y b)).dying.self = false := by
  have ab : a ≤ b := le_self_add.trans l
  have run : MemberRun A y a t :=
    ⟨g,ab.trans e,fun _ h => (hold _ h.1 h.2).1,fun _ h => (hold _ h.1 h.2).2.1⟩
  obtain ⟨v,av,vb,_,made⟩ := face_read run.run l e
  exact life.reset (atTime A.h v) y _ made (hold v av (vb.trans e)).1 (hold b ab e).1
    (hold v av (vb.trans e)).2.2

/-- An observed rear whose actual occupant has no death announcement lends its depth. -/
theorem lends_of_awake {portal : Portal s A.M}
    (actor : ∀ z, (portal.repair z).toActor = A.F z)
    (rear : observesRear (localView portal A.h x b) j)
    (side : (localView portal A.h x b).side j = portal.repair (A.h w b))
    (off : (A.F (A.h w b)).dying.self = false) :
    lendsDepth (localView portal A.h x b) j := by
  refine ⟨rear,?_⟩
  rw [side]
  rw [← actor] at off
  exact off

end
end Gacs.Paper.Seventeen
