module

public import Gacs.Paper.S15.Live
public import Gacs.Paper.S14.Arm

/-! The nongerm case of 15.5 at a fresh
activation. The table hypotheses are local
tests of the produced letters, independent
of any path or history. C14.16 and the written
assignment in 14.5 are needed from the final
transition. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {x : ℤ} {n : ℕ}

structure LetterRules : Prop where
  fromVac : ∀ u z, Ten.produced A.M.L A.M.Tr u z →
    (A.F u.center).kind = .vac → ¬(A.F z).kind.live
  writes : projects A.F A.call A.M armLess
  eligible : ∀ u j k, k ≠ .germ → A.call u j k → armLess u j

/-- With a current live letter and a dead
previous state the latter was specifically
latent. A previous vacancy cannot explain
new live matter under C12.5. -/
theorem old_latent (r : LetterRules A)
    (b : producedRow A x n) (c : liveAt A x (n+1)) (l : ¬liveAt A x n) :
    (A.F (A.h x n)).kind = .latent := by
  have h : (A.F (A.h x n)).kind ≠ .vac := fun v => r.fromVac _ _ b v c
  exact by_contradiction (fun z => l ⟨h,z⟩)

/-- The previous date itself is an actual
read. For a nongerm the two opposite
explanations cannot compete, so it also
selects the parent in Definition 14.5. -/
theorem grid_read (g : Grid A) (r : LetterRules A)
    (b : producedRow A x n) (c : liveAt A x (n+1)) (l : ¬liveAt A x n)
    (z : (A.F (A.h x ↑(n+1))).kind ≠ .germ) :
    ∃ j, animationRead A (tick (Ten.shift x j A.M.B) n) (tick x (n+1)) j := by
  have e := old_latent A r b c l
  obtain ⟨j,k,i,t,_,f,d,y,w⟩ := r.writes (atTime A.h n) x _ b e c z
  refine ⟨j,rfl,old_row A g,z,b,?_⟩
  have k' : (A.F (A.h x ↑(n+1))).kind = k := congrArg (fun v => v.kind) w
  have m : k ≠ .germ := k' ▸ z
  apply sole_parent
  · change explains _ (A.F (A.h x ↑(n+1))).toCell _ _
    rw [w]
    exact ⟨t,f,d,y,rfl⟩
  intro h
  have a := r.eligible _ _ _ m t
  have b' := r.eligible _ _ _ z h.1
  have b₁ := y.2.1.1
  have b₂ := h.2.2.2.1.2.1.1
  cases j
  · exact unique_arm _ b₁ b₂ ⟨a,b'⟩
  · exact unique_arm _ b₂ b₁ ⟨b',a⟩

/-- Thus a clean transition to a non-germ
from a dead old state supplies the exact
printed parental step with lag one, live
donor, clean donor site, and unit displacement. -/
theorem grid_parent (g : Grid A) (r : LetterRules A)
    (t : intact A x (n+1)) (p : soundRow A x n)
    (c : liveAt A x (n+1)) (l : ¬liveAt A x n)
    (z : (A.F (A.h x ↑(n+1))).kind ≠ .germ) :
    ∃ y, |y-x| = 1 ∧ intact A y n ∧ liveAt A y n ∧
      parental A (tick y n) (tick x (n+1)) := by
  obtain ⟨j,h⟩ := grid_read A g r (g.correct _ _ t p) c l z
  let y := Ten.shift x j A.M.B
  have f : parental A (tick y n) (tick x (n+1)) := by
    refine ⟨?_,?_,j,h⟩
    · rw [g.period]
      simp only [tick,Nat.cast_succ,Ten.one]
      exact add_le_add_right (by norm_num) _
    · rw [g.period]
      simp only [tick,Nat.cast_succ,Ten.one]
      exact add_lt_add_right (by norm_num) _
  have d := parent_link A _ _ f
  have e : |y-x| = 1 := d.2.1.trans (by simp [g.width])
  exact ⟨y,e,p _ e.le,d.2.2.1,f⟩

end
end Gacs.Paper.Fifteen
