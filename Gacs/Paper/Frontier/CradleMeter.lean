module

public import Gacs.Paper.Frontier.CradleDebit

/-! An old printing pitch pays one actual March countdown for each additional age. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}

theorem meter : MeterGoal := by
  intro p δ r x v t funds h last
  let q := fun i => (r.cell (h.letters i)).2
  let age := fun i => (q i).repair.age.val
  let timer := fun i => (q i).marchWait.val
  have run (i : ℕ) (l : i ≤ h.n) (present : (q i).kind ≠ .member) :
      age 0 ≤ age i ∧ 132*age i + timer 0 ≤ 132*age 0 + timer i + i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have trace := h.move i l
      have prior : (q i).kind ≠ .member := by
        have kind : (q i).kind = (q (i+1)).kind := by
          rcases (r.table funds).switch _ _ trace with keep|finish
          · exact keep.1
          exact (finish_survives finish trace.2.2).2.2.2.2.resolve_left present
        exact kind ▸ present
      obtain ⟨front,paid⟩ := ih (by omega) prior
      obtain ⟨_,_,call⟩ := r.side trace.1
      have pay := debit call trace.2.1 trace.2.2 prior present
      change age i ≤ age (i+1) ∧
        132*age (i+1)+timer i ≤ 132*age i+timer (i+1)+1 at pay
      omega
  have end' : (q h.n).kind ≠ .member := by unfold q; rw [h.last]; exact last
  have bound : timer h.n ≤ 132 := Nat.le_of_lt_succ (q h.n).marchWait.isLt
  have top := run h.n le_rfl end'
  dsimp only
  change (r.cell (r.h x v)).2.repair.age.val ≤ (r.cell (r.h x t)).2.repair.age.val ∧ _
  unfold atCell
  change _ ∧ 132*(r.cell (r.h x t)).2.repair.age.val ≤
    132*(r.cell (r.h x v)).2.repair.age.val+h.n+132 ∧
    (t ≤ v+266*r.s.high →
      (r.cell (r.h x t)).2.repair.age.val ≤ (r.cell (r.h x v)).2.repair.age.val+4)
  have fst : h.letters 0 = r.h x v := h.first
  have lst : h.letters h.n = r.h x t := h.last
  rw [←fst,←lst]
  change age 0 ≤ age h.n ∧ 132*age h.n ≤ 132*age 0+h.n+132 ∧
    (t ≤ v+266*r.s.high → age h.n ≤ age 0+4)
  refine ⟨top.1,by omega,fun short => ?_⟩
  have := h.calls short
  omega

end
end Gacs.Paper.Frontier.Cradle.Splice

