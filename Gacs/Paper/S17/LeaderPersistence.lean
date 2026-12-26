module

public import Gacs.Paper.S17.OldLeader
public import Gacs.Paper.Gap15.Cutoff

/-! G → 16.1. An old nonmember along the protected strip cannot have been installed since its opening. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

/-- A high age denotes exactly the old, nongranting stock
distinguished in the cover argument. -/
structure Mature (c : Cell s) (n : ℕ) : Prop where
  live : c.kind.live
  former : c.kind ≠ .member
  age : s.U-1 ≤ c.age.val+n

/-- A paid strip shorter than the attribution interval
cannot contain a late grant of any old nonmember, regardless
of whether the grant was aligned with the current origin. -/
theorem Column.old_unbroken (c : Column A x a t) (law : Table A)
    (orders : germOrders A) (span : t ≤ a+reachSpan s)
    (stock : Mature (atCell A ⟨x,t⟩) m)
    (limit : m ≤ lossJ s) : Column.unbroken A x a t := by
  by_contra interruption
  unfold Column.unbroken at interruption
  push Not at interruption
  obtain ⟨d,⟨after,upto⟩,act,off⟩ := interruption
  let w : Sweep A (oneGap s x) a t := {
    ground := c.ground
    width := c.width
    low := c.low
    date := fun _ => d
    stamp := by
      intro y hy
      rw [one_mesh.mp hy]
      exact ⟨after.le,upto,act,off⟩
    clean := by
      intro y hy q hq sw
      rw [one_mesh.mp hy] at sw ⊢
      exact c.check q ⟨after.trans hq.1,hq.2⟩ sw }
  have halo₀ : halo A (oneGap s x) a t := by
    intro y hy
    rw [one_mesh.mp hy]
    exact c.other
  have l : mesh s (oneGap s x) x := one_mesh.mpr rfl
  have paid := within_J (span.trans (add_le_add_right
      (le_self_add.trans (inside_full s) : reachSpan s ≤ attribSpan s) _))
  have small : (ageAt A ⟨x,t⟩).val ≤ stopAt s+budgetJ s := by
    by_cases g : (atCell A ⟨x,t⟩).kind = .germ
    · exact w.germ_all law orders c.ready halo₀ l upto le_rfl paid g
    exact w.outside law l upto le_rfl paid stock.live ((cases_live stock.live g).resolve_left stock.former)
  have cost := law.budget.cover
  have large : s.U-1 ≤ (ageAt A ⟨x,t⟩).val+m := stock.age
  unfold lossJ at limit cost
  omega

/-- If the column has no dead switches, it is actually live
throughout the late suffix. A long dwell from an untested
dormant start is excluded by the previous-switch observation. -/
theorem Column.old_live (c : Column A x a t)
    (alive : Column.unbroken A x a t)
    (late : a+A.M.P.upper < v) (end' : v ≤ t)
    (law : Table A) (live : (atCell A ⟨x,t⟩).kind.live) :
    (atCell A ⟨x,v⟩).kind.live := by
  exact (c.preserved law alive late end' le_rfl
    (show presentResidue A x t (index (atCell A ⟨x,t⟩).toHead) from ⟨live,rfl⟩)).1

end
end Gacs.Paper.Seventeen.Locus
