module

public import Gacs.Paper.S17.Rejoin

/-! 17.2 → JoinedArm.repayment. A first member loss is a true death. Except at doomed Finish the elapsed time since the grant pays the two upper periods needed to observe the parent mark. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol credit ClearClock near)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a v d t : Time}
    {f : Gap15.Fields A} {q i : ℕ}

/-- At a tested exit the last live letter before the switch is a Member.
A live output would still be a Member, even if Finish took place. -/
theorem Loss.dead (l : Loss A x i v d) (g : Ground A) (table : Gap15.Table A)
    (test : guard A.M A.h (baseAt A x i) d true) :
    ¬(A.F (A.h (baseAt A x i) d)).kind.live := by
  intro live
  obtain ⟨b,k,o,_⟩ := prior g.regular.finite (zero_le.trans_lt l.lt) l.change
  have old : (A.F (A.h (baseAt A x i) b)).kind = .member := by
    have e := max_lt l.lt o.1
    rw [←throughout g.regular.right o (le_max_right v b) e]
    exact l.held _ (le_max_left _ _) e
  have seen : (A.F (A.h (baseAt A x i) b)).kind.live := by simp [old,Kind.live]
  have read := permitted g.tests g.regular.right g.regular.finite k o
    (g.letters _ seen).1 (arm_self A.M test)
  apply l.gone
  rcases table.switch _ _ ⟨prior_legal g.regular.right o read,seen,live⟩ with y|y
  · exact y.1.symm.trans old
  exact (Fifteen.finish_survives y live).2.2.2.2.elim id (fun z => z.symm.trans old)

/-- The two-step service estimate need not test a dead successor for
retirement. Only a letter strictly before the loss can pay for a switch. -/
theorem spend_last {m : Gap15.DieTable A} (y : Gap15.Timed m)
    (g : Ground A) (l : a < d) (z : d ≤ a+2*A.M.P.lower)
    (run : Gap15.checkedSwitches A x a d) (start : credit m 2 (A.h x a))
    (safe : ∀ b ∈ Set.Ico a d, ¬Gap15.terminal (A.F (A.h x b)))
    (gone : ¬(A.F (A.h x d)).kind.live) : False := by
  have one := fun w e => y.spend (k:=1) (w:=w) start (by decide) (safe a ⟨le_rfl,l⟩) e
  have alive := Gap15.shortHold g z run (fun v => (A.F v).kind.live)
    (fun _ h => (g.letters _ h).1) start.1 (fun _ e => (one _ e).1)
  apply gone
  refine alive ?_ d ⟨l.le,le_rfl⟩
  intro b k ok old w step
  have strict := lt_of_le_of_ne k.2 (fun eq => gone (eq ▸ ok b ⟨k.1.le,le_rfl⟩))
  exact (y.spend (k:=0) (one _ old) (by decide) (safe b ⟨k.1.le,strict⟩) step).1

/-- No member that began without a death announcement can die inside
two upper periods unless an actual actor was already at its terminal cut. -/
theorem mature {m : Gap15.DieTable A} (y : Gap15.Timed m)
    (g : Ground A) (l : a < d) (ratio : A.M.P.upper ≤ 2*A.M.P.lower)
    (run : Gap15.checkedSwitches A x a d) (live : (A.F (A.h x a)).kind.live)
    (off : (A.F (A.h x a)).dying.self = false)
    (safe : ∀ b ∈ Set.Ico a d, ¬Gap15.terminal (A.F (A.h x b)))
    (gone : ¬(A.F (A.h x d)).kind.live) : a+2*A.M.P.upper ≤ d := by
  have fresh := y.fresh live off
  rcases le_or_gt d (a+2*A.M.P.lower) with h|h
  · exact (spend_last y g l h run ⟨live,fun j => lt_trans (by decide) (fresh.2 j)⟩ safe gone).elim
  have k : a < a+2*A.M.P.lower := lt_add_of_pos_right _ (mul_pos (by norm_num) A.M.P.pos)
  have mid := y.pair (k:=2) g le_rfl (x:=x) (a:=a)
    (fun u z => run _ ⟨z.1,z.2.trans h.le⟩)
    (fun u z => safe _ ⟨z.1,z.2.trans_lt h⟩) le_rfl fresh k _ ⟨k.le,le_rfl⟩
  by_contra! short
  have rest : d ≤ a+2*A.M.P.lower+2*A.M.P.lower := by
    rw [add_assoc,←two_mul]
    exact short.le.trans (by gcongr)
  exact spend_last y g h rest (fun b e => run _ ⟨k.trans e.1,e.2⟩) mid
    (fun b e => safe _ ⟨k.le.trans e.1,e.2⟩) gone

end
end Gacs.Paper.Seventeen
