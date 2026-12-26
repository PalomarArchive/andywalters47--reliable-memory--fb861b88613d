module

public import Gacs.Paper.Gap15.FaceStart

/-! G → §15.17, x2 or x3. Remove the protected-edge exception for an interior member and identify the origin of a newborn. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d) {x y : ℤ} {r : Bool} {a b u v t : Time} {i k : ℕ}

open Seventeen.Locus Gap15
variable {o : ℤ}

namespace FaceStart
variable {j : Stage p d}
variable (e : j.FaceStart x r a b t)
include e

/-- Choose an actual preceding interval of constant local letters,
long enough after startup to observe both adjacent sites. -/
theorem previous :
    ∃ u, a+2*j.A.M.P.upper ≤ u ∧ u < b ∧
      ∀ v ∈ Set.Ico u b, j.A.h x v = j.A.h x u ∧
        j.A.h (Gap15.near j.A x r) v = j.A.h (Gap15.near j.A x r) u ∧
        ¬freeFace j.A x r v := by
  obtain ⟨z,w,_,_,_,d,_,l,p⟩ := e.enter.prior
  have short : a+2*j.A.M.P.upper < b :=
    lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_right
      (by norm_num : (2:Time) ≤ 4) zero_le) _) e.long
  obtain ⟨u,s,k⟩ := exists_between (max_lt l short)
  have du := (le_max_left _ _).trans_lt s
  have prev := p u ⟨du,k⟩
  refine ⟨u,(le_max_right _ _).trans s.le,k,?_⟩
  intro v q
  obtain ⟨x₀,y₀,f⟩ := p v ⟨du.trans_le q.1,q.2⟩
  exact ⟨x₀.trans prev.1.symm,y₀.trans prev.2.1.symm,f⟩

/-- Either an actual opposite-side grant created the exposed
member, or the old pair were siblings right up to the breakpoint.
The installation branch gives the paid read as well as the marked
donor and its position, without assuming the donor persisted. -/
theorem fork (fund : Gap15.funded j.s)
    (age : away (j.occupant x t) (splitYears+1)) :
    (∃ v, a < v ∧ v < b ∧ v+j.A.M.P.lower/4 ≤ b ∧ b < v+j.A.M.P.upper ∧
      Ingress j.A x v b (!r) ∧ switch j.A.h x b ∧ AtGrant j.A x b (!r)) ∨
    (∃ u, a+2*j.A.M.P.upper ≤ u ∧ u < b ∧
      ∀ v ∈ Set.Ico u b, siblings (j.occupant x v)
        (j.occupant (Gap15.near j.A x r) v) r) := by
  obtain ⟨u,h,l,old⟩ := e.previous
  have from₀ := le_self_add.trans h
  have end₀ := e.enter.byTime
  have new := e.enter.run b ⟨le_rfl,end₀⟩
  have origin := (e.enter.run t ⟨end₀,le_rfl⟩).1
  by_cases live : (j.occupant x u).kind.live
  · have ongoing (v) (d : v ∈ Set.Icc u t) : (j.occupant x v).kind.live := by
      rcases lt_or_ge v b with q|q
      · change (j.A.F (j.A.h x v)).kind.live
        rw [(old v ⟨d.1,q⟩).1]
        exact live
      have g : (j.occupant x v).kind = .member := (e.enter.run _ ⟨q,d.2⟩).1
      rw [g]
      trivial
    have warm : j.A.M.P.upper ≤ u :=
      (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 2)).trans (e.warm.trans from₀)
    obtain ⟨run,_⟩ := j.inside_run fund warm
      (e.bound.trans (add_le_add_left from₀ _)) (l.le.trans end₀)
      (fun _ k => e.seen _ ⟨from₀.trans k.1,k.2⟩) ongoing origin age
    refine Or.inr ⟨u,h,l,?_⟩
    intro v d
    have m := run.live v ⟨d.1,d.2.le.trans end₀⟩
    have addr := (j.stored fund run d.1 (d.2.le.trans end₀)).trans
      (j.stored fund run l.le end₀).symm
    have side : ¬endCell r (j.markAt x v).toHead := by
      unfold endCell index
      rw [addr]
      exact new.2.1
    exact by_contradiction fun n => (old v d).2.2 ⟨m,side,n⟩
  have dormant (v) (q : v ∈ Set.Ico u b) : ¬(j.A.F (j.A.h x v)).kind.live := by
    rw [(old v q).1]
    exact live
  have miss (v) (q : v ∈ Set.Ico u b) : ¬member j.A x v := by
    intro m
    apply dormant v q
    unfold member at m
    rw [m]
    trivial
  have birth : Entrance j.A x u b := by
    refine ⟨l,Or.inr ⟨j.A.h x u,⟨u,l,fun v f g => (old v ⟨f.le,g⟩).1⟩,?_⟩,new.1,
      fun v m n => miss v ⟨m,n⟩⟩
    intro eq
    have g := new.1
    unfold member at g
    rw [eq] at g
    exact miss u ⟨le_rfl,l⟩ g
  have cut : young j.A x u b := by
    intro v g k notMem on
    rcases k.eq_or_lt with a'|a'
    · subst v
      exact (notMem new.1).elim
    exact (dormant _ ⟨g,a'⟩ on).elim
  have clean : FrontTests j.A x u b :=
    ⟨(e.ready h).warm,fun y d v g k => (e.ready h).test y d v g (k.trans end₀)⟩
  obtain ⟨v,side,lt,pay,hi,call⟩ := birth.paid_origin (j.table fund) j.ground clean le_rfl cut
  have issued : received j.A x u b side := ⟨birth,v,lt,hi,call⟩
  have grant := at_grant issued (j.protocol fund) j.ground clean le_rfl
  have link := grant.joint
  have back : side = !r := by
    have bad : side ≠ r := by rintro rfl; exact new.2.2 link
    cases side <;> cases r <;> first | rfl | exact (bad rfl).elim
  subst side
  have av : a < v := lt_of_add_lt_add_right ((add_le_add_right
    (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 2)) a).trans_lt
      (h.trans_lt (l.trans hi)))
  exact Or.inl ⟨v,av,lt,pay,hi,call,birth.change,grant⟩

end FaceStart

end Stage
end
end Gacs.Paper.Frontier
