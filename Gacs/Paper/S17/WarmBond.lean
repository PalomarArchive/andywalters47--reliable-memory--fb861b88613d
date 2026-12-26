module

public import Gacs.Paper.S17.WarmDates
public import Gacs.Paper.S17.Pending
public import Gacs.Paper.S17.ClockConnection

/-! §17.2. Recover the entire observation interval from actual local reads at one joint. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

/-- A joint can be used either at an actual aperture of pending
commands, or after the two dwells of prior agreement required
by the glue lemma. No future alignment is imposed. -/
def liveJoint (j : Stage p d) (x : ℤ) (k : ℕ) (a t : Time) :=
  member j.A (Seventeen.baseAt j.A x k) a ∧
  member j.A (Seventeen.baseAt j.A x (k+1)) a ∧ joint j.A x a k ∧
  ((j.outstanding (Seventeen.baseAt j.A x k) true a t ∧
      j.outstanding (Seventeen.baseAt j.A x (k+1)) false a t) ∨
    ∀ w ∈ Set.Ico a (a+2*j.M.P.upper), joint j.A x w k)

/-- Starting at such an actual contact, the two member runs
alone carry the joint through the target date. -/
theorem liveJoint.carries (edge : j.liveJoint x k a b) (f : funded j.s)
    (left : MemberRun j.A (Seventeen.baseAt j.A x k) a t)
    (right : MemberRun j.A (Seventeen.baseAt j.A x (k+1)) a t)
    (stop : t ≤ b) : joint j.A x t k := by
  rcases edge with ⟨_,_,here,⟨l,r⟩|past⟩
  · exact (j.clocks f left right here
      (fun _ h => l _ ⟨h.1,h.2.trans stop⟩)
      (fun _ h => r _ ⟨h.1,h.2.trans stop⟩)).kept here
  let P := fun c : Config ℤ j.L.S => siblings
    (j.A.F (c (Seventeen.baseAt j.A x k))).toCell
    (j.A.F (c (Seventeen.baseAt j.A x (k+1)))).toCell true
  refine row_induction (g:=j.h) (a:=a) (b:=t) (grid p.qread j.w j.n) P ?_ ⟨left.first,le_rfl⟩
  intro u h prev
  rcases lt_or_ge u (a+2*j.M.P.upper) with early|late
  · exact past u ⟨h.1,early⟩
  have link := j.glue_at (r:=true) f (left.during le_rfl h.1 h.2)
    (by rw [forward_site];exact right.during le_rfl h.1 h.2)
    late (fun v s => by rw [forward_site];exact prev _ s)
  rw [forward_site] at link
  exact link

/-- The retained sweep supplies a genuine column as soon
as the first member is present. -/
theorem retained_run (ret : Retained j.A x a b)
    (safe : j.pitchGuard x a b) (on : k<j.s.Q)
    (av : a ≤ v) (vt : v ≤ t) (tb : t ≤ b)
    (beginAt : member j.A (Seventeen.baseAt j.A x k) v) :
    MemberRun j.A (Seventeen.baseAt j.A x k) v t :=
  ⟨j.ground,vt,fun w h =>
    ret.stays k on v av (vt.trans tb) beginAt w h.1 (h.2.trans tb),
    fun w h => safe k on w ⟨av.trans h.1,h.2.trans tb⟩⟩

end Stage

end
end Gacs.Paper.Frontier
