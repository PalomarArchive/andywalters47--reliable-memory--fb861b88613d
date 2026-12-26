module

public import Gacs.Paper.S17.Pulse

/-! Lemma 17.2 part 4. Prove that a sustained true fracture purges
all inherited wrong-direction requests from an intact shoulder.
The proof uses one coolTime timer and only the actual inputs. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level} {j k : Bool} {d : ℕ}

def source (u : Input (Marked s)) (j k : Bool) :=
  ∀ r, discrepancy (rows u) r → r = j ∧ ask u r = k

/-- A genuine signal for this contact cannot seed a wrong mark
regardless of the deadline or previous content. -/
theorem fresh_zero {u : Input (Marked s)} (r : Bool) (g : source u j k)
    (y : discrepancy (rows u) r) :
    drain j k d (freshPulse r (ask u r)) = 0 := by
  obtain ⟨e,m⟩ := g r y
  apply (drain_bounds _ _ _ _).1.mpr
  intro x
  apply x.2.2
  rw [m,e]
  exact ⟨by cases j <;> norm_num [freshPulse,points,mark,sign],rfl⟩


/-- For the complete priority rule a bad mark of bounded length
can only persist by spending one thaw call if shorter bad inputs
have been removed. -/
theorem reduced (u : Input (Marked s)) (p : Counter coolTime)
    (g : source u j k)
    (c : ∀ r, receives (rows u) r → ¬foul j k d (frost (u.side r) (loaded coolTime))) :
    drain j k (d+1) (emit u p) = 0 ∨
      drain j k (d+1) (emit u p) < drain j k (d+1) (frost u.center p) := by
  have b : ∀ r (h : receives (rows u) r),
      drain j k (d+1) (sendPulse (frost (u.side r) (loaded coolTime)) r h.2.1) = 0 := by
    intro r h
    exact (drain_bounds _ _ _ _).1.mpr (clean_copy h.2.1 h.2.2 (c r h))
  unfold emit
  split
  · rename_i y
    exact Or.inl (fresh_zero false g y)
  split
  · rename_i y
    exact Or.inl (fresh_zero true g y)
  split
  · rename_i y
    exact Or.inl (b false y.1)
  split
  · rename_i y
    exact Or.inl (b true y)
  exact pays

/-- A stale assignment is irrelevant at radius zero because all
nonempty pulse distances start at one. -/
theorem radius_zero (z : Frost) (j k : Bool) : ¬foul j k 0 z := by
  rintro ⟨h,d,_⟩
  unfold Fourteen.height at d
  omega

/-- A received directed mark is served once every mark arriving from
the other side is strictly farther from its own tip. -/
theorem forward (u : Input (Marked s)) (p : Counter coolTime)
    (f : ∀ r, ¬discrepancy (rows u) r)
    (h : receives (rows u) j)
    (g : ∀ r, receives (rows u) r → r = j ∨
      Fourteen.height (u.side j).frozen < Fourteen.height (u.side r).frozen) :
    emit u p = sendPulse (frost (u.side j) (loaded coolTime)) j h.2.1 := by
  unfold emit
  rw [ite_eq_right (f _),ite_eq_right (f _)]
  cases j
  · have z : leftNearer (rows u) := ⟨h,fun e => ((g _ e).resolve_left Bool.noConfusion).le⟩
    rw [dite_eq_left z]
  have y : ¬leftNearer (rows u) := fun e =>
    (e.2 h).not_gt ((g _ e.1).resolve_left Bool.noConfusion)
  rw [dite_eq_right y,dite_eq_left h]

/-- The exposed tip is served with the correct fresh mark
independently of the old contents or flank requests. -/
theorem starts (u : Input (Marked s)) (p : Counter coolTime)
    (f : source u j k) (r : discrepancy (rows u) j) : emit u p = freshPulse j k := by
  have z := (f j r).2
  unfold emit
  cases j
  · rw [ite_eq_left r,z]
  have e : ¬discrepancy (rows u) false := fun g => Bool.noConfusion (f false g).1
  rw [ite_eq_right e,ite_eq_left r,z]

end
end Gacs.Paper.Seventeen
