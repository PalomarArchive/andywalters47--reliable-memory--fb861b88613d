module

public import Gacs.Paper.S17.ClockConnection
public import Gacs.Paper.S17.FirstClock

/-! §17.2 → grantRead. Derive the two opening observations of a real grant. Pending calls on other edges are separate. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}
namespace Stage
variable (j : Stage p d) {x : ℤ} {r : Bool} {n : ℕ} {a u b t : Time}

open Gap15 (near)

/-- A genuine physical installation on the recipient
prevents any later update there from still reading before it. -/
theorem after_birth (born : switch j.A.h x a) :
    j.outstanding x r a b := by
  intro v e i f early _
  exact (f.stable a early e.1 born).elim

/-- The opposite column was marked at the joint. Any
update pending then saw an absent child. It cannot change
the age by either Heal-sync, March or Finish. -/
theorem after_donation (g : AtGrant j.A x a r)
    (parent : MemberRun j.A (near j.A x r) a b) :
    j.outstanding (near j.A x r) (!r) a b := by
  let y := near j.A x r
  intro v e u f early change
  have old := f.held a early.le e.1
  have mem : (j.A.F (atTime j.A.h u y)).kind = .member := by
    change (j.A.F (j.A.h (near j.A x r) u)).kind = .member
    rw [←old]
    exact g.parent
  have next : (j.A.F (j.A.h y v)).kind.live := by
    have z := parent.live v ⟨e.1.le,e.2⟩
    change (j.A.F (j.A.h (near j.A x r) v)).kind = .member at z
    rw [show (j.A.F (j.A.h y v)).kind = .member from z]
    trivial
  have inner : ¬endCell (!r) (j.A.F (atTime j.A.h u y)).toHead := by
    change ¬endCell (!r) (j.A.F (j.A.h (near j.A x r) u)).toHead
    rw [←old]
    exact g.inward
  have pin : (j.A.F (atTime j.A.h u y)).frozen.val ≠ 0 := by
    change (j.A.F (j.A.h (near j.A x r) u)).frozen.val ≠ 0
    rw [←old]
    exact g.marked
  have hold := (marked_donor (j:=!r) j.memberUpdates f.called mem next inner
    (g.prior u (e.1.trans f.short) early)).2 pin
  exact (change hold.2.2.2).elim

/-- The receipt at either physical side supplies precisely the
joint and the two outstanding clock conditions. No clock event
after the installation has to be known in advance. -/
theorem grant_open {o : ℤ} {i : ℕ}
    (fund : Gap15.funded j.s)
    (lt : u ≤ t)
    (leftTest : FrontTests j.A (Seventeen.baseAt j.A o i) a t)
    (rightTest : FrontTests j.A (Seventeen.baseAt j.A o (i+1)) a t)
    (got : received j.A (Seventeen.baseAt j.A o i) a u true ∨
      received j.A (Seventeen.baseAt j.A o (i+1)) a u false) :
    member j.A (Seventeen.baseAt j.A o i) u ∧
    member j.A (Seventeen.baseAt j.A o (i+1)) u ∧ joint j.A o u i ∧
    (MemberRun j.A (Seventeen.baseAt j.A o i) u b →
      j.outstanding (Seventeen.baseAt j.A o i) true u b) ∧
    (MemberRun j.A (Seventeen.baseAt j.A o (i+1)) u b →
      j.outstanding (Seventeen.baseAt j.A o (i+1)) false u b) := by
  rcases got with l|h
  · have g := at_grant l (j.protocol fund) j.ground leftTest lt
    have parent := g.parent
    have contact := g.joint
    have after := j.after_donation (b:=b) g
    rw [forward_site] at parent contact after
    exact ⟨g.child,parent,contact,fun _ => j.after_birth l.1.change,after⟩
  have g := at_grant h (j.protocol fund) j.ground rightTest lt
  have parent := g.parent
  have contact := Thirteen.swap _ _ _ g.joint
  have after := j.after_donation (b:=b) g
  rw [prior_site] at parent contact after
  exact ⟨parent,g.child,contact,after,fun _ => j.after_birth h.1.change⟩

end Stage
end
end Gacs.Paper.Frontier
