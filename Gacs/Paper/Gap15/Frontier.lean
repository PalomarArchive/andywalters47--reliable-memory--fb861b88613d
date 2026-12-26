module

public import Gacs.Paper.Gap15.NextMember

/-! G, §§15.16–17. Recover the last right-exposed member in a partially swept gap. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n : ℕ} {b : Boundary p n}

variable {x y o : ℤ} {t : Time}

/-- A member of a specified raw origin at an interior position. -/
def belonging (A : Scene s S D) (o x : ℤ) (t : Time) :=
  baseAt A ⟨x,t⟩ = o ∧ (atCell A ⟨x,t⟩).kind = .member

/-- Strict order of two sites with the same origin gives
strict order of their unwrapped addresses. -/
theorem addressBefore (v : x < y)
    (z : baseAt A ⟨x,t⟩ = baseAt A ⟨y,t⟩) :
    addrAt A ⟨x,t⟩ < addrAt A ⟨y,t⟩ := by
  change x-addrAt A ⟨x,t⟩*s.B = y-addrAt A ⟨y,t⟩*s.B at z
  exact (mul_lt_mul_iff_of_pos_right (show (0:ℤ) < s.B by
    exact_mod_cast (limits s).2.1)).mp (by omega)

/-- Once the left cut is in the range of a rightward repair,
a full healing arm past that cut is strictly beyond the center. -/
theorem farSide (start : o+(center s-(delta:ℤ))*s.B ≤ y)
    (past : y+(healSpan:ℤ)*s.B < x) (fit : baseAt A ⟨x,t⟩ = o) :
    center s+(delta:ℤ) < addrAt A ⟨x,t⟩ := by
  have pos : (0:ℤ) < s.B := by exact_mod_cast (limits s).2.1
  change x-addrAt A ⟨x,t⟩*s.B = o at fit
  have z : center s-(delta:ℤ)+(healSpan:ℤ) < addrAt A ⟨x,t⟩ := by
    apply (mul_lt_mul_iff_of_pos_right pos).mp
    rw [add_mul]
    omega
  unfold healSpan at z
  omega

namespace Boundary

def intruder (b : Boundary p n) (x : ℤ) :=
  inside (b.strip healSpan) x ∧ belonging A (b.baseHere 0) x b.endTime

/-- A right sibling of a member beyond the trim either
touches the final edge, contradicting its exposure, or is a
second member of the same origin strictly farther right. -/
theorem onward (d : Protocol p) (h : b.Exit 0) (w : b.Rival 0)
    (face : b.Face) (see : halo A (b.strip 0) (b.time 0) b.endTime)
    (start : b.baseHere 0+(center s-(delta:ℤ))*s.B ≤ b.site 0)
    (g : b.intruder x) (sib : siblings (atCell A ⟨x,b.endTime⟩)
      (atCell A ⟨x+s.B,b.endTime⟩) true) :
    b.intruder (x+s.B) := by
  have q : b.Survey 0 := h.test n le_rfl
  have pos : (0:ℤ) < s.B := by exact_mod_cast (limits s).2.1
  have fit : fitsRight A (b.strip 0) ⟨x,b.endTime⟩ := g.2.1
  have m : (s.B:ℤ) ∣ b.site n - x := fits_aligned A fit
  have l : x < b.site n := g.1.2
  have r : x+s.B < b.site n := by
    have r' := Int.le_of_dvd (sub_pos.mpr l) m
    have r₀ : x+s.B ≠ b.site n := by
      intro e
      apply face.finalEdge
      unfold joined
      rw [← e,q.width,add_sub_cancel_right]
      exact sib
    omega
  have l₀ : (b.strip 0).l ≤ (b.strip healSpan).l := by
    simp [strip]; positivity
  have u : (b.strip healSpan).l < x+s.B := by have := g.1.1; omega
  have a : mesh s (b.strip 0) (x+s.B) := by
    refine ⟨⟨l₀.trans_lt u,r⟩,?_⟩
    change (s.B:ℤ) ∣ b.site n - (x+s.B)
    rw [← sub_sub]
    exact dvd_sub m (dvd_refl _)
  have k : q.sweep.date (x+s.B) ≤ b.endTime := (q.sweep.stamp _ a).2.1
  have legal := q.sweep.legal_after d.table a k le_rfl sib.2.1
  have old := q.sweep.cutMember d.table w.orders w.ready see a k le_rfl
    (within_split h.limit) (d.table.budget.safeAge (Nat.le_add_right _ _)) sib.2.1
  have high := farSide start g.1.1 g.2.1
  have low : 0 ≤ addrAt A ⟨x,b.endTime⟩ := by unfold center at high; omega
  have e : baseAt A ⟨x,b.endTime⟩ = baseAt A ⟨b.site n,b.endTime⟩ := fit
  have k₀ := addressBefore l e
  have k₁ : addrAt A ⟨b.site n,b.endTime⟩ < s.Q := h.inner.2
  have k₂ : addrAt A ⟨x,b.endTime⟩+1 < s.Q := by omega
  obtain ⟨mem,next⟩ := nextMember (x := atCell A ⟨x,b.endTime⟩)
    ⟨low,k₀.trans k₁⟩ (show center s ≤ addrAt A ⟨x,b.endTime⟩ by omega)
    k₂ g.2.2 sib legal old
  have e₁ : baseAt A ⟨x+s.B,b.endTime⟩ = baseAt A ⟨x,b.endTime⟩ := by
    have c := (adjacent_origin x true _ _).2 next
    simpa [consistent,neighborSite,sign,baseAt] using c.symm
  exact ⟨⟨u,r⟩,e₁.trans g.2.1,mem⟩

end Boundary

end
end Gacs.Paper.Gap15
