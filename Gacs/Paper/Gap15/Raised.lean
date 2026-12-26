module

public import Gacs.Paper.Gap15.BackJump

/-! G → §15.17, x2. The grant branch supplies an actual prior exposure, same origin, a paid donor switch, and the complete creation read used by §15.16. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d) {x y : ℤ} {r : Bool} {a b u v t : Time} {i k : ℕ}

open Seventeen.Locus Gap15
variable {o : ℤ}

/-- A jump back to the parent uses its real letter at the read
and the switch which installed that letter. It may not use
the donor's later state at the child's installation. -/
structure Raised (x : ℤ) (r : Bool) (u b : Time) : Prop where
  paid : u+j.A.M.P.lower/4 ≤ b
  prior : u < b
  recent : b < u+j.A.M.P.upper
  step : switch j.A.h x b
  issued : Ingress j.A x u b (!r)
  linked : AtGrant j.A x b (!r)
  exposed : freeFace j.A (Gap15.near j.A x (!r)) r u
  origin : Fifteen.baseAt j.A ⟨Gap15.near j.A x (!r),u⟩ = Fifteen.baseAt j.A ⟨x,b⟩
  copied : ageAt j.A ⟨Gap15.near j.A x (!r),u⟩ = ageAt j.A ⟨x,b⟩
  witness : ∃ v ≤ u, u < v+j.A.M.P.upper ∧ switch j.A.h (Gap15.near j.A x (!r)) v ∧
    created j.fields j.sleeper.wait (Gap15.near j.A x (!r)) x v b

namespace FaceStart
variable {j : Stage p d}
variable (e : j.FaceStart x r a b t)
include e

/-- Recover the actual opposite-side paid order, including
the missing neighbor necessary for the parent's own exposure. -/
theorem raised_at {c : Time} (stop : c ≤ t) (fund : Gap15.funded j.s) (l : a < u) (z : u < c)
    (pay : u+j.A.M.P.lower/4 ≤ c) (hi : c < u+j.A.M.P.upper)
    (call : Ingress j.A x u c (!r)) (sw : switch j.A.h x c)
    (grant : AtGrant j.A x c (!r)) : j.Raised x r u c := by
  let P := j.protocol fund
  have m : (atCell j.A ⟨x,c⟩).kind = .member := grant.child
  obtain ⟨latent,_,can,_,_⟩ := call.issued m P.heal
  obtain ⟨live,base,eq,age⟩ := call.copy P.table rfl
  let y := Gap15.near j.A x (!r)
  have dark : Gap15.near j.A y r = x := by
    have k := back_site j.A x (!r)
    rw [Bool.not_not] at k
    exact k
  have exposed : freeFace j.A y r u := by
    refine ⟨eq.trans m,?_,?_⟩
    · have k := can.2.1
      rw [Bool.not_not] at k
      exact fun n => k (.inl ⟨can.1,n⟩)
    rw [dark]
    exact fun q => q.2.1.2 latent
  have view : viewed j.A y u := fun w h g =>
    e.tests _ (Or.inr ⟨!r,rfl⟩) w (l.trans g) (h.trans (z.le.trans stop))
  have ready : j.A.M.P.upper ≤ u :=
    (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 2)).trans (e.warm.trans l.le)
  obtain ⟨v,earlier,window,step⟩ := recent_live j.ground view live ready
  obtain ⟨w,wu,actual,letter,latest⟩ :=
    Thirteen.latest j.ground.regular.right j.ground.regular.finite y u
  have f := call.explainsAt
  simp only [Gap15.issuer,m,reduceCtorEq,ite_false] at f
  obtain ⟨k,g⟩ := P.heal.read (atTime j.A.h u) x _ (!r) call.1 m f
  exact ⟨pay,z,hi,sw,call,grant,exposed,base,age,w,wu,
    window.trans_le (add_le_add_left (latest v earlier step) _),actual,u,z,!r,
    call.1,(donorSite call).trans letter,k,g⟩

/-- Specialization to a creation at the final opening. -/
theorem raised (fund : Gap15.funded j.s) (l : a < u) (z : u < b)
    (pay : u+j.A.M.P.lower/4 ≤ b) (hi : b < u+j.A.M.P.upper)
    (call : Ingress j.A x u b (!r)) (sw : switch j.A.h x b)
    (grant : AtGrant j.A x b (!r)) : j.Raised x r u b :=
  e.raised_at e.enter.byTime fund l z pay hi call sw grant

end FaceStart

end Stage
end
end Gacs.Paper.Frontier
