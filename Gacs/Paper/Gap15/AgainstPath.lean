module

public import Gacs.Paper.Gap15.MemberPath
public import Gacs.Paper.Gap15.Wing
public import Gacs.Paper.Gap15.Facing

/-! G, 15.16 → 15.17. Charge opposite-side replacement against the same moving boundary. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n : ℕ} {b : Boundary p n}

namespace Boundary

/-- A right boundary ending inside the swept strip. It either
reaches the common starting time or enters through the left
cut. Healing charges refer to its actual read and switch dates. -/
def opposing (b : Boundary p n) (d : Protocol p) (x : ℤ) :=
  ∃ m, ∃ r : EdgeTrace (band A b.origin) false b.endTime m, Nonempty (r.Wing d) ∧
    (b.time 0 = r.t 0 ∨ -r.x 0 ≤ b.x 0) ∧ x ≤ r.spot m ∧ r.spot m < b.site n

/-- The two paths cannot cross, and the nested donor calls
can recover at most a healing arm from their common left cut. -/
theorem opposing.bound {d : Protocol p} {x : ℤ} (u : b.opposing d x)
    (a : b.Face) : x ≤ (b.strip healSpan).l := by
  obtain ⟨m,r,⟨w⟩,start,h,l⟩ := u
  have e : 0 < (s.B:ℤ) := by exact_mod_cast (limits s).2.1
  change b.origin + -r.x m * (s.B:ℤ) < b.origin + b.x n * (s.B:ℤ) at l
  have endpoint : -r.x m < b.x n :=
    (mul_lt_mul_iff_of_pos_right e).mp (lt_of_add_lt_add_left l)
  have z : -r.x 0 ≤ b.x 0 := by
    rcases start with t|t
    · exact (a.track.noncrossing r t endpoint).le
    exact t
  have j := mul_le_mul_of_nonneg_right (w.bound.trans (add_le_add_left z _)) e.le
  rw [add_mul] at j
  change x ≤ b.origin + -r.x m * (s.B:ℤ) at h
  change x ≤ b.origin + b.x 0*s.B + (healSpan:ℤ)*s.B
  omega

/-- The shortened strip is still wide enough for §15.17,
including the loss of one full healing arm on the far side. -/
theorem Exit.trim (h : b.Exit 0) :
    (gapLB paidIsland:ℤ) + 1 ≤ b.shift n-healSpan := by
  have u := h.endPoint.elim id (fun w => b.late le_rfl w)
  have z : gapLB paidIsland+1+healSpan ≤ radius := by decide
  omega

/-- Only a live member with no backward right boundary inside
the recovery model could invalidate the age-aware opening.
This alternative is stated over the actual final configuration. -/
theorem swept (d : Protocol p) (h : b.Exit 0) (path : b.Moving) (w : b.Rival 0)
    (face : b.Face) :
    Opening A (b.strip healSpan) b.endTime (stopAt s + splitYears) ∨
    ∃ x, inside (b.strip healSpan) x ∧ fitsRight A (b.strip 0) ⟨x,b.endTime⟩ ∧
      (atCell A ⟨x,b.endTime⟩).kind = .member ∧ ¬b.opposing d x := by
  have q := h.test n le_rfl
  obtain ⟨t,g⟩ := b.size h.trim
  have r : b.site 0 ≤ (b.strip healSpan).l := by
    simp [strip]; positivity
  have inter := (inside_origin (A := A) (G := b.strip healSpan) (t := b.endTime)
    h.inner (h.start.trans r)).2
  apply or_iff_not_imp_left.mpr
  intro bad
  by_contra u
  refine bad ⟨by rw [q.width]; exact t,by rw [q.width]; exact g,inter,?_⟩
  intro x loc e v
  have loc' : inside (b.strip 0) x := ⟨by simpa [strip] using r.trans_lt loc.1,loc.2⟩
  rcases occupants d h path w loc' e v with y|m
  · exact y
  exact False.elim (u ⟨x,loc,e,m,fun z => loc.1.not_ge (z.bound face)⟩)

end Boundary

end
end Gacs.Paper.Gap15
