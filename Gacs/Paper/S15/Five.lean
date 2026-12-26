module

public import Gacs.Paper.S15.Choice

/-! The explicit exception in L13.14(a)
at the exposure step of p.148. A damaged
five-site germ can be entirely inside the
island with both ends protected. Test the
claimed exposure, March and Purge steps. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable (s : Level)

def five (z : ℤ) := -2 ≤ z ∧ z ≤ 2

def fiveSize : GSize s := ⟨4,by have := (stages s).1; omega⟩
structure StageDate (s : Level) where
  start : Age s
  room : start.val+4*purgeCalls+2 < s.stop

variable (u : StageDate s)

def fiveStart : Age s := u.start
def fiveEnd := stageUntil (fiveStart s u) (fiveSize s)

def fiveCells (z : ℤ) : Cell s :=
  {icy s 0 z with
    kind := if five z then .germ else .latent
    age := ⟨u.start.val+1,by have := stages s; have := u.room; omega⟩
    frozen := Fourteen.blank
    size := fiveSize s
    stageStart := fiveStart s u
    stageEnd := fiveEnd s u}

/-- Starting one age into the computation
portion, the printed stage is long enough
that even one age increment every tick
cannot end protection in four purge times. -/
theorem five_time :
    u.start.val+4*purgeCalls+2 < s.stop ∧
    4*purgeCalls+2 < s.plan.R*(fiveSize s).val/10 ∧
    u.start.val+4*purgeCalls+2 < (fiveEnd s u).val := by
  refine ⟨u.room,?_⟩
  have p := s.plan.large
  have q := s.plan.wide
  have k : 17010 ≤ s.plan.R :=
    (Nat.mul_le_mul_left 210 (Nat.pow_le_pow_left q 2)).trans
      (Nat.le_of_dvd (by omega) s.plan.aligned)
  simp only [purgeCalls,p₀,delta,fiveEnd,stageUntil,fiveSize,fiveStart]
  omega

/-- The initial damaged letters are legal,
with exactly the five live addresses centered
at Q/2, one tick past the given stage start. -/
theorem five_data (z : ℤ) (p : five z) :
    (fiveCells s u z).kind = .germ ∧ (fiveCells s u z).addr.val = center s+z ∧
    (fiveCells s u z).age.val = u.start.val+1 ∧ valid (fiveCells s u z) := by
  have h := (icy_data s 0 z (by unfold five at p; omega)).1
  exact ⟨ite_eq_left p,h,rfl,by simp [fiveCells,p,valid,Twelve.legal,icy,jointCell]⟩

/-- All four interior links pass D13.6
in both directions. -/
theorem five_pair (z : ℤ) (j : Bool) (p : five z) (q : five (z+sign j)) :
    siblings (fiveCells s u z) (fiveCells s u (z+sign j)) j := by
  obtain ⟨a,b,_⟩ := five_data s u z p
  obtain ⟨c,d,_⟩ := five_data s u _ q
  have e : (fiveCells s u (z+sign j)).addr.val = (fiveCells s u z).addr.val+sign j := by
    rw [b,d]; ring
  refine ⟨by simp [a,Kind.live],by simp [c,Kind.live],
    Or.inl ⟨age_link _ _ j rfl e,e,by simp [a,c],?_,?_⟩,rfl,?_⟩
  · simp [growthLink,a]
  · simp [growthLink,c]
  intro _ _ _ _
  exact ⟨rfl,rfl⟩

end
end Gacs.Paper.Fifteen
