module

public import Gacs.Paper.Gap15.Charge

/-! G → 15.12. Derive the movements of the paid walk from the raw boundary visits. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {n : ℕ}
    {p : Fields A} {i j : ℕ} {v w : Tip s}

private theorem same_tip (x : v.x = w.x) (r : v.read = w.read) (d : v.debt = w.debt) :
    v = w := by
  cases v; cases w; simp_all

namespace Boundary
variable (b : Boundary p n)

/-- A retained step is either the observed animation, a return
with an actual marking call, or a crossing to a fresh inner site.
The source interval can include previously skipped turns. -/
theorem actual (h : i < n) (u : b.visit j i) (keep : b.keep b.markedAt (i+1))
    (a : b.atSite j v) (e : b.atSite (i+1) w)
    (y : Stay A v (b.time j) (b.time (i+1)))
    (z : corresponds p (y.reads y.ticks) (b.site i) (b.stop i)) :
    Motion y w := by
  rcases b.jump i h with r|r
  · obtain ⟨t,_,k,_,q,f,g⟩ := b.heal i h r
    let input := ports A.M.L (Fields.nearby (A := A) (b.site (i+1)) t)
    have side : (p.input input).side k = (y.reads y.ticks).u.center := by
      rw [z.1]
      exact congrArg p.repair q
    have child : w.read.u.center.healing =
        Seventeen.revivedCount (p.input input) k (b.delay input.center) := by
      rw [e.2.2.1]
      exact g
    let rev : Revival y := ⟨p.input input,k,b.delay input.center,side,f,w.read,child⟩
    have o : rev.tip = w := by
      refine same_tip ?_ rfl ?_
      · change v.x-1 = w.x
        rw [a.1,e.1,u.2.1,r]
      change v.debt+1 = w.debt
      rw [a.2.1,e.2.1,b.balance u,b.push r]
    rw [←o]
    exact Motion.outward rev
  by_cases q : b.x (i+1) ≤ b.peak i
  · obtain ⟨k,⟨f⟩⟩ := b.return_log h r q keep e.2.2
    refine Motion.back ?_ ?_ f
    · rw [a.1,e.1,u.2.1]; exact r
    rw [b.base_exact a u,b.base_exact e (b.here _)]
    refine le_antisymm (b.mono (by omega)) (b.under _ fun j l => ?_)
    rcases l.eq_or_lt with m|m
    · rw [m]; exact q
    exact b.before (by omega)
  apply Motion.beyond
  rw [b.base_exact a u,e.1]
  exact lt_of_not_ge q

end Boundary

end
end Gacs.Paper.Gap15
