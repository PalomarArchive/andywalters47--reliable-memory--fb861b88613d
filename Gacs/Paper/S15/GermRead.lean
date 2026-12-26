module

public import Gacs.Paper.S15.Cone

/-! D14.5 and the germ growth case
cited on p.150, separated from the nongerm
restriction of 14.18(a) under #4149. An
actual input must meet the animation test
of Algorithms 14.14 and 14.16. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level}

def germCall (u : Input (Actor s)) (j : Bool) (k : Kind) :=
  k = .germ ∧ u.center.kind = .latent ∧ (u.side j).wish (!j) = .germ

def germOrder (u : Input (Actor s)) (j : Bool) :=
  germCall u j .germ ∧ adapt u j = .animate

/-- For every sprout view, projecting to
the actor fields preserves exactly the test
for a successful germ animation. No sizes or
random choices need to be supplied to it. -/
theorem germ_order (u : Input (Sprout s)) (r : Time) (j : Bool) :
    germOrder (onActors u) j ↔ germResponse u r j = .animate := by
  rw [germOrder,animate_iff,germ_animate]
  simp only [germCall,onActors,true_and]
  tauto

def commissioned (u : Input (Actor s)) (j : Bool) :=
  (!j) = decide (center s < (u.side j).addr.val)

/-- A germ offer actually emitted by
Algorithm 14.15 points outwards in the
direction determined by Algorithm 14.14. -/
theorem actual_offer (u : Input (Actor s)) (j : Bool) (x : Sprout s)
    (r : Time) (k : x.addr = (u.side j).addr)
    (o : gOffer x r (!j) = some .germ) : commissioned u j := by
  have p := ((g_offer _ _ _).mp o).2.1
  simpa only [commissioned,attempt,k] using p

/-- A cell cannot be the result of two
opposite correctly directed germ expansions.
This uses the nonwrapped addresses of the
originating colony. -/
theorem one_direction (u : Input (Actor s)) (x : Cell s) (j : Bool)
    (a : explains u x (germCall u) j) (b : explains u x (germCall u) (!j))
    (e : commissioned u j) (f : commissioned u (!j)) : False := by
  have i := a.2.2.1
  have k := b.2.2.1
  cases j <;> simp [commissioned,sign] at i k e f <;> omega

/-- A genuine listener-side animation
realizing the assigned sibling fields has a
D14.5 parent if every competing explanation
is backed by the indicated direction. -/
theorem germ_parent {u : Input (Actor s)} {x : Cell s}
    (e : ∃ j, explains u x (germCall u) j)
    (f : ∀ j, explains u x (germCall u) j → commissioned u j) :
    ∃ j, Fourteen.parent u x (germCall u) j := by
  obtain ⟨j,b⟩ := e
  exact ⟨j,sole_parent _ _ _ _ b (fun a => one_direction u x j b a (f j b) (f _ a))⟩

end
end Gacs.Paper.Fifteen
