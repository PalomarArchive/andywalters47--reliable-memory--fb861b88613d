module

public import Gacs.Paper.Gap15.MotionInput

/-! G → 15.16. Use one physical area for all prefixes of a revisiting boundary and both visible donor directions. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {x l r : ℤ} {n i j : ℕ} {a t u v : Time}

namespace Boundary
variable {b : Boundary p n}

/-- The view of a swept interior cell never needs a port
outside the actual spatial range of the route. -/
theorem contained.ports (v : b.contained l r)
    (w : A.M.B = s.B) (hi : i ≤ n) (e : mesh s (b.bay 0 i) x) :
    x ∈ Set.Icc l r ∧ ∀ d, near A x d ∈ Set.Icc l r := by
  have a := (v 0 (Nat.zero_le n)).1
  have c := (v i hi).2
  have h : b.site 0 < x := by simpa [bay,strip] using e.1.1
  have k : x < b.site i := e.1.2
  have g : (s.B:ℤ) ∣ b.site i-x := e.2
  have m : (s.B:ℤ) ∣ x-b.site 0 := by
    convert dvd_sub (b.aligned 0 i) g using 1
    ring
  have y := Int.le_of_dvd (sub_pos.mpr h) m
  have z := Int.le_of_dvd (sub_pos.mpr k) g
  refine ⟨⟨by omega,by omega⟩,?_⟩
  intro d
  rw [near,w]
  cases d <;> simp only [Ten.shift,Set.mem_Icc,Bool.false_eq_true,ite_false,ite_true] <;> omega

/-- Every prefix obtains the same physical guards from the
original area. A return may revisit a position many times. -/
theorem Face.surveys (f : b.Face) (bound : b.contained l r)
    (c : clearArea A l r (b.time 0) b.endTime)
    (ready : 2*A.M.P.upper ≤ b.time 0)
    (g : Ground A) (w : A.M.B = s.B) (low : A.M.P.lower = s.low) :
    b.surveyed 0 := by
  intro i hi
  refine ⟨fun j hj => f.deaths j (hj.trans_le hi),g,low,w,le_rfl,?_⟩
  intro x e t ht _
  have h := (bound.ports w hi (x := x) e).1
  exact c.testedAt ready h (lt_of_lt_of_le ht.1 le_self_add)
    (ht.2.trans (b.time_mono le_rfl (Nat.succ_le_succ hi)))

/-- Read the actual two neighbors throughout every swept
prefix, including the observation horizon immediately before
the start of the sweep. -/
theorem contained.views (bound : b.contained l r)
    (c : clearArea A l r (b.time 0) b.endTime)
    (ready : 2*A.M.P.upper ≤ b.time 0) (w : A.M.B = s.B)
    (hi : i ≤ n) (e : mesh s (b.bay 0 i) x)
    (d : t ∈ Set.Icc (b.time 0) (b.time (i+1))) :
    viewed A x t ∧ ∀ j, viewed A (near A x j) t := by
  obtain ⟨a,z⟩ := bound.ports w hi e
  have u : t ∈ Set.Icc (b.time 0) b.endTime :=
    ⟨d.1,d.2.trans (b.time_mono le_rfl (Nat.succ_le_succ hi))⟩
  exact ⟨c.viewAt ready a u,fun j => c.viewAt ready (z j) u⟩

end Boundary

end
end Gacs.Paper.Gap15
