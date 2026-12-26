module

public import Gacs.Paper.Gap15.ClockCutPrior

/-! G · §16.4 → §20.2. At any threatened exit the member being updated still has both required contacts, and neither a death call nor a new doom decision is enabled. This applies also to the old read of the first call. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}


open Fifteen Gap15
namespace CutStart
variable {j : Stage p e} (cs : j.CutStart o a b k)

include cs


theorem keep (on : n < j.s.Q) (date : b < v) (hi : v ≤ splitEnd j.s b)
    (held : ∀ w ∈ Set.Ico b v, j.continuingRow o w) :
    member j.A (Nineteen.place j.s o n) v ∧
    (stateRow j.r j.h o v n).doomed = false := by
  let y := Nineteen.place j.s o n
  let P := fun z => (j.A.F z).kind = .member ∧ (j.A.F z).doomed = false
  have priorGood (w : Time) (h : w ∈ Set.Ico b v) : P (j.h y w) :=
    ⟨((held w h).1.2 n on).2,(held w h).2 n on⟩
  by_cases prev : switch j.h y v
  case neg =>
    by_contra present
    obtain ⟨t,bt,tv,sw,absent,_⟩ := firstExit (x:=y) (P:=P)
      j.ground.regular.right j.ground.regular.finite date.le (priorGood b ⟨le_rfl,date⟩) present
    have eq := le_antisymm tv (le_of_not_gt fun f => absent (priorGood t ⟨bt.le,f⟩))
    exact prev (eq ▸ sw)
  obtain ⟨u,sw,step,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt date) prev
  have was : P (j.h y u) := by
    rcases le_total b u with h|h
    · exact priorGood _ ⟨h,step.1⟩
    change P (j.A.h y u)
    rw [←throughout j.ground.regular.right step h date]
    exact priorGood b ⟨le_rfl,date⟩
  have active : (j.A.F (j.h y u)).kind.live := by rw [was.1]; trivial
  have occ := (j.ground.letters _ active).1
  obtain ⟨t,ut,lag,time,_,read⟩ := Fourteen.observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite sw step occ (cs.safe n on v ⟨cs.before.trans date.le,hi⟩)
  have warm : a+j.M.P.upper ≤ v :=
    (add_le_add le_rfl (by rw [two_mul];exact le_self_add)).trans (cs.warm.trans date.le)
  have pos := j.M.P.pos
  have weak : t ∈ Set.Ico a v :=
    ⟨(lt_of_add_lt_add_right (warm.trans_lt time)).le,
      (lt_add_of_pos_right _ (by positivity : 0 < j.M.P.lower/4)).trans_le lag⟩
  have still (w : Time) (h : w ∈ Set.Ico t v) : j.h y t = j.h y w :=
    (throughout j.ground.regular.right step ut.le weak.2).trans
      (throughout j.ground.regular.right step (ut.le.trans h.1) h.2).symm
  obtain ⟨row,d,f⟩ := cs.prior_state hi held on weak date still
  have safe := cs.safe n on t ⟨weak.1,weak.2.le.trans hi⟩
  refine survives_cut (j.physical (atTime j.h t) y _ read)
    (row.2 n on).2 (j.cohort_read on row safe) d ?_ f
  let i := j.inputAt y t
  change Control.keepDoom i = false
  rcases le_total t b with early|after
  · have same : stateRow j.r j.h o t n = stateRow j.r j.h o b n :=
      congrArg j.r.state (still _ ⟨early,date⟩)
    apply (Control.end_retained i _).trans d
    change j.s.U-3*j.s.Q < (stateRow j.r j.h o t n).age.val
    rw [same]
    have := cs.old on
    have sz := (stages j.s).1
    have space : 4*j.s.Q ≤ j.s.U := le_add_self
    omega
  apply Control.same_neighbors i false d
  intro side ok
  obtain ⟨l,loc,_,seen⟩ := j.field_neighbor on row safe side ok
  change (i.side side).2.core.val.doomed = false
  change i.side side = _ at seen
  rw [seen]
  exact (held _ ⟨after,weak.2⟩).2 l loc

end CutStart


end Stage

end
end Gacs.Paper.Frontier
