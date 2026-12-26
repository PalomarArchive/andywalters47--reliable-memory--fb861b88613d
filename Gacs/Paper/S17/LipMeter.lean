module

public import Gacs.Paper.S17.LipLock

/-! §17.2. A protected lip surviving a full priority interval has dropped any old exposed mark. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
/-- Continued exposure and a retained Decay mark would
force the two-phase Die call. This argument uses only actual
physical observations, even on the last clipped dwell. -/
theorem must_unmark (run : MemberRun j.A x a t) (room : a+266*j.s.high ≤ t)
    (always : ∀ u ∈ Set.Icc a t, anyExposed (Control.read (j.readControl x u))) :
    ∃ u ∈ Set.Icc a t, j.flagged x u = false := by
  by_contra no
  refine (actualPurge j).paid run.run (fun _ l e => run.active ⟨l,e⟩) room ?_
  intro u z lo hi write live
  have hot : j.flagged x u = true :=
    Bool.eq_true_of_not_eq_false (fun cold => no ⟨u,⟨lo,hi⟩,cold⟩)
  exact (j.physical (atTime j.h u) x z write).charges
    (run.live u ⟨lo,hi⟩) live (always _ ⟨lo,hi⟩) hot

/-- A mark at the end of a wholly exposed interval therefore
needs a genuinely exhausted member. It cannot come from a
carried bit or an expired large countdown. -/
theorem marked_while_exposed (run : MemberRun j.A x a t)
    (room : a+j.s.high+266*j.s.high ≤ t) (small : t ≤ a+100000*j.s.high)
    (credit : 300006 ≤ j.markLeft x a)
    (always : ∀ u ∈ Set.Icc a t, anyExposed (Control.read (j.readControl x u)))
    (hot : j.flagged x t = true) :
    ∃ u ∈ Set.Icc a t, exhausted (Control.read (j.readControl x u)).center := by
  have first := run.during le_self_add (le_self_add.trans room) le_rfl
  obtain ⟨u,g,clear⟩ := must_unmark first room
    (fun v h => always v ⟨le_self_add.trans h.1,h.2⟩)
  have au : a ≤ u := le_self_add.trans g.1
  have paid := j.mark_credit (run.until au g.2) (g.2.trans small)
  obtain ⟨w,date,z,act,_,_,_,why⟩ := j.immediate (run.during au g.2 le_rfl)
    (small.trans (add_le_add_left au _)) clear (by omega) hot
  have az : a ≤ z := le_of_add_le_add_right ((g.1.trans date.1.le).trans act.short.le)
  have zt := act.before.le.trans date.2
  exact ⟨z,⟨az,zt⟩,(why.resolve_right (fun q => q.1 (always z ⟨az,zt⟩))).2⟩
end Stage

end
end Gacs.Paper.Frontier
