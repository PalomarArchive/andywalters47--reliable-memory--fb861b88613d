module

public import Gacs.Paper.Gap15.Actual
public import Gacs.Paper.Gap15.Lifespan

/-! G → 15.12 and 15.13. Compile arbitrary raw visits, including missed fast marks, to the paid walk. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {n m : ℕ}
    {p : Fields A} {i : ℕ} {v w : Tip s} {a b : Time}

/-- Adjoin one actual local move without modifying preceding
dates or the state at the end of the previous prefix. -/
def Walk.snoc (z : Walk A m) (d : Stay A (z.edge m) (z.time m) b)
    (loc : d.site = z.origin+(z.edge m).x*s.B) (act : Motion d w) : Walk A (m+1) where
  origin := z.origin
  edge j := if j ≤ m then z.edge j else w
  time j := if j ≤ m then z.time j else b
  step j l := by
    have w₀ : j ≤ m := by omega
    rw [ite_eq_left w₀,ite_eq_left w₀]
    by_cases h : j+1 ≤ m
    · rw [ite_eq_left h,ite_eq_left h]
      exact z.step j h
    rw [ite_eq_right h,ite_eq_right h,show j = m by omega]
    exact ⟨d,loc,act⟩

namespace Boundary
variable (b : Boundary p n)

/-- At every retained visit there is a genuine paid walk from
the initial site. The final read is freely chosen among the real
neighborhoods with the same center and timers. -/
theorem derive (h : i ≤ n) (k : b.keep b.markedAt i) {v : Tip s} (f : b.atSite i v) :
    ∃ m, ∃ z : Walk A m, z.origin = b.origin ∧ z.time 0 = b.time 0 ∧
      (z.edge 0).x = b.x 0 ∧ z.time m = b.time i ∧ z.edge m = v := by
  induction i using Nat.strong_induction_on generalizing v with
  | ind i ih =>
    cases i with
    | zero =>
      let z : Walk A 0 := ⟨fun _ => v,fun _ => b.time 0,b.origin,
        fun _ t => False.elim (Nat.not_lt_zero _ t)⟩
      exact ⟨0,z,rfl,rfl,f.1,rfl,rfl⟩
    | succ i =>
      obtain ⟨j,r,first,selected⟩ := b.pick b.markedAt i
      obtain ⟨w,l,y,x,e⟩ := b.charge (by omega : i ≤ n) r selected
      have motion := b.actual h r k l f y e
      obtain ⟨m,z,o,t,u,a,c⟩ := ih j (Nat.lt_succ_of_le r.1) (r.1.trans (by omega)) first l
      have st : ∃ d : Stay A (z.edge m) (z.time m) (b.time (i+1)),
          d.site = z.origin+(z.edge m).x*s.B ∧ Motion d v := by
        rw [c,a,o]
        exact ⟨y,x,motion⟩
      obtain ⟨d,q,g⟩ := st
      refine ⟨m+1,z.snoc d q g,o,?_,?_,?_,?_⟩ <;> simp [Walk.snoc,t,u]

/-- At any date through the last visible interval, compress all
unmarked returns and include the time they used. The resulting
stretch has the exact starting and ending physical positions. -/
theorem stretch (h : i ≤ n) (l : a ≤ b.time (i+1)) :
    Nonempty (Stretch A (b.site 0) (b.site i) (b.time 0) a) := by
  obtain ⟨j,r,first,selected⟩ := b.pick b.markedAt i
  obtain ⟨w,f,y,_,_⟩ := b.charge h r selected
  obtain ⟨m,z,o,t,u,d,e⟩ := b.derive (r.1.trans h) first f
  refine ⟨⟨m,z,t,?_,?_,?_⟩⟩
  · rw [e,d]
    exact l.trans y.retreat
  · rw [o,u]; rfl
  rw [o,e,f.1,r.2.1]
  rfl

end Boundary

end
end Gacs.Paper.Gap15
