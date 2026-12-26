module

public import Gacs.Paper.S13.Boundary

/-! Algorithm 13.3. One invocation of March, observing
the old neighborhood. The delay is p₁ from (12.7).
These results concern its own write, not concurrent
changes by Heal-sync or Finish. -/

@[expose] public section

namespace Gacs.Paper.Thirteen

open MeasureTheory Twelve
open scoped Classical ENNReal
noncomputable section

variable {s : Level}

def plus (x : Cell s) : Cell s :=
  {x with age := if a : x.age.val+1 < s.U then ⟨x.age.val+1,a⟩ else x.age}

/-- At a true end, allow a member in its last 105 ages to take the
prospective March step past an outer nonmember one age behind. -/
def _root_.Gacs.Paper.EndPermit {s : Level} (x y : Cell s) (j : Bool) : Prop :=
  x.kind = .member ∧ endCell j x.toHead ∧ y.kind ≠ .member ∧
  s.U ≤ x.age.val + 105 ∧ y.age.val + 1 = x.age.val

def mayMarch (u : Ten.Input (Cell s)) :=
  u.center.frozen.val = 0 ∧ u.center.age.val < s.U-1 ∧
    ∀ j, u.adjacent j → siblings u.center (u.side j) j →
      siblings (plus u.center) (u.side j) j ∨ EndPermit u.center (u.side j) j

def march (u : Ten.Input (Cell s)) (w : Counter p₁) : Cell s × Counter p₁ :=
  (if (waitStep true w).1 ∧ mayMarch u then plus u.center else u.center,
    (waitStep true w).2)

/-- March increments by exactly one before the last
age and does not touch the address or frozen pointer. -/
theorem plus_age {x : Cell s} (a : x.age.val < s.U-1) :
    (plus x).age.val = x.age.val+1 ∧ (plus x).addr=x.addr ∧ (plus x).frozen=x.frozen := by
  simp [plus,show x.age.val+1 < s.U by omega]

/-- The delayed algorithm really writes if and only
if the current action is due and all three tests pass. -/
theorem moves (u : Ten.Input (Cell s)) (w : Counter p₁) :
    (march u w).1 ≠ u.center ↔ w.val = 1 ∧ mayMarch u := by
  simp only [march,fires]
  split
  · rename_i k
    have a := (plus_age k.2.2.1).1
    exact iff_of_true (fun e => by rw [e] at a; omega) k
  · simp_all

/-- In particular a frozen cell or a cell at the last
age cannot advance even when the timer is ready. -/
theorem stationary (u : Ten.Input (Cell s)) (w : Counter p₁)
    (h : u.center.frozen.val ≠ 0 ∨ u.center.age.val = s.U-1) :
    (march u w).1 = u.center := by
  by_contra p
  obtain ⟨a,b,_⟩ := ((moves _ _).mp p).2
  omega

/-- The actual prospective test either preserves the original sibling
or satisfies the exact terminal allowance. -/
theorem march_link_choice (u : Ten.Input (Cell s)) (w : Counter p₁) {j : Bool}
    (a : u.adjacent j) (h : siblings u.center (u.side j) j) :
    (march u w).1 = u.center ∨
      ((march u w).1 = plus u.center ∧ u.center.age.val < s.U-1 ∧
        (siblings (plus u.center) (u.side j) j ∨ EndPermit u.center (u.side j) j)) := by
  unfold march
  split
  · rename_i g
    exact Or.inr ⟨rfl,g.2.2.1,g.2.2.2 _ a h⟩
  · exact Or.inl rfl

/-- Away from the one new allowance, the original literal link persists. -/
theorem march_link (u : Ten.Input (Cell s)) (w : Counter p₁) {j : Bool}
    (a : u.adjacent j) (h : siblings u.center (u.side j) j)
    (ordinary : ¬EndPermit u.center (u.side j) j) :
    (march u w).1 = u.center ∨
      ((march u w).1 = plus u.center ∧ u.center.age.val < s.U-1 ∧
        siblings (plus u.center) (u.side j) j) := by
  rcases march_link_choice u w a h with still|⟨eq,age,permit⟩
  · exact .inl still
  exact .inr ⟨eq,age,permit.resolve_right ordinary⟩

/-- If the nearer cell and its farther neighbor both
try to increment at one observation, the first and
second separate time-consistency tests cannot both
succeed. This includes the cut. -/
theorem sole {x y : Cell s} (a : x.age.val < s.U-1) (b : y.age.val < s.U-1)
    (first : consistentTime (plus x) y) (second : consistentTime x (plus y)) :
    False := by
  have z : 4 ≤ s.U := by have l := (stages s).1; unfold Level.U; omega
  have f := (plus_age a).1
  have g := (plus_age b).1
  have p : centerDist (plus x) = centerDist x := rfl
  have q : centerDist (plus y) = centerDist y := rfl
  simp only [consistentTime,common,straddle,ahead,layer,cutPair,p,q,f,g] at first second
  omega

/-- The two directions may have different timer
phases. If two neighbors act from a common view, then
and neither has an end allowance, the pair remains linked. -/
theorem march_pair (u v : Ten.Input (Cell s)) (w z : Counter p₁) (j : Bool)
    (a : u.adjacent j) (b : v.adjacent (!j))
    (l : u.side j = v.center) (r : v.side (!j) = u.center)
    (h : siblings u.center v.center j)
    (left : ¬EndPermit u.center v.center j)
    (right : ¬EndPermit v.center u.center (!j)) :
    siblings (march u w).1 (march v z).1 j ∧
    ((march u w).1 = u.center ∨ (march v z).1 = v.center) := by
  have x := march_link u w a (l.symm ▸ h) (by rw [l];exact left)
  have y := march_link v z b (r.symm ▸ swap _ _ _ h) (by rw [r];exact right)
  rw [l] at x
  rw [r] at y
  rcases x with e|⟨e,g,u'⟩ <;> rcases y with f|⟨f,k,v'⟩ <;> rw [e,f]
  · exact ⟨h,Or.inl rfl⟩
  · exact ⟨by simpa using swap _ _ _ v',Or.inl rfl⟩
  · exact ⟨u',Or.inr rfl⟩
  · exact False.elim (sole g k (link_facts _ _ _ u').1
      (link_facts _ _ _ (swap _ _ _ v')).1)

end
end Gacs.Paper.Thirteen
