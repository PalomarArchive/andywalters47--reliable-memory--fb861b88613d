module

public import Gacs.Paper.S17.TipGrant

/-! §17.2. Trace a surviving exposed flank backward to a real retained donor. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

variable {r : Bool}

/-- Once the sweep holds its members, an outward neighbor
absent now was absent throughout the retained interval. -/
theorem outwardClear.before (clear : j.outwardClear x r k t)
    (ret : Retained j.A x a b) (tb : t ≤ b) (w : Time) (h : w ∈ Set.Icc a t) :
    j.outwardClear x r k w :=
  fun l on out mem => clear l on out (ret.stays l on w h.1 (h.2.trans tb) mem t h.2 tb)

/-- Choose the first actual installation in a previously missing
position. This uses only the local switch history. -/
theorem member_entry (at' : a ≤ t) (old : ¬member j.A x a)
    (now : member j.A x t) : ∃ u, u ≤ t ∧ Entrance j.A x a u := by
  obtain ⟨u,l,h,change,new,earlier⟩ := firstExit (x:=x)
    (P:=fun y => (j.A.F y).kind ≠ .member) j.ground.regular.right
    j.ground.regular.finite at' old (not_not.mpr now)
  exact ⟨u,h,l,change,not_not.mp new,earlier⟩

/-- A new outward endpoint can only have received its age from
the immediately preceding member toward the inside. At that
earlier date all farther outward positions remain absent. -/
theorem inward_grant (f : funded j.s) (safe : j.watchedRow x a b)
    (ret : Retained j.A x a b) (on : k < j.s.Q)
    (clear : j.outwardClear x r k t) (tb : t ≤ b)
    (rise : Entrance j.A (Seventeen.baseAt j.A x k) a v) (vt : v ≤ t)
    (small : Seventeen.young j.A (Seventeen.baseAt j.A x k) a b) :
    ∃ l < j.s.Q, outwardOf (!r) k l ∧
      (if r then l+1=k else k+1=l) ∧
      ∃ u, a ≤ u ∧ u < v ∧ member j.A (Seventeen.baseAt j.A x l) u ∧
        j.outwardClear x r l u ∧
        (stateRow j.r j.h x v k).age = (stateRow j.r j.h x u l).age := by
  obtain ⟨g,u,au,uv,parent,copy,space⟩ := rise.donor_age (j.protocol f)
    j.ground (safe _ on) (vt.trans tb) small
  have old := clear.before ret tb u ⟨au,uv.le.trans vt⟩
  have idx := ret.aligned k on v rise.later.le (vt.trans tb) rise.new
  change innerAddr j.s ((j.A.F (j.A.h (Seventeen.baseAt j.A x k) v)).addr.val + sign g) at space
  rw [idx] at space
  have dir : g = !r := by
    by_contra wrong
    have same : g=r := by cases g <;> cases r <;> simp_all only [Bool.not_true,Bool.not_false,not_true_eq_false]
    subst g
    obtain ⟨l,h,p,w,_⟩ := pitch_adjacent j x space
    rw [p] at parent
    exact old l h w parent
  subst g
  obtain ⟨l,h,p,w,near⟩ := pitch_adjacent j x space
  rw [Bool.not_not] at near
  rw [p] at parent copy
  have one : if r then l+1=k else k+1=l := by
    cases r <;> simp only [outwardOf,Bool.not_false,Bool.not_true,Bool.false_eq_true,
      ite_false,ite_true] at w near ⊢
    · have n := near (k+1)
      omega
    have n := near (l+1)
    omega
  refine ⟨l,h,w,one,u,au,uv,parent,?_,copy⟩
  intro n loc out
  rcases near n out with h|h
  · subst n
    exact rise.old u au uv
  exact old n loc h

end Stage

end
end Gacs.Paper.Frontier
