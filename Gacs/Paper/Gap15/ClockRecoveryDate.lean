module

public import Gacs.Paper.Gap15.ClockRecoveryJump

/-! G · §17.2 → §20.2. Even a changed target pitch cannot be in the voting band on return unless the centre was already within one colony width of Process. Compare the two real rows through an unaffected interior column. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m : ℕ} {i j : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {w r₀ : Time} {i : ℕ}


open Gap15 Fifteen



open Ballot
namespace Restart
variable {e : j.Pending} (q : e.Restart w b a t k)
include q

set_option maxRecDepth 4000 in
theorem price (f : funded j.s) (room : 400000000 ≤ j.s.plan.R)
    (fresh : e.freshRow w) (cost : 3*j.s.high ≤ w)
    (band : j.protectedBand e.y e.a (leadIn j.s w) e.v)
    (on : i < j.s.Q) (ready : Ballot.reached j e.y a i) :
    w < b ∧ j.s.process ≤ (stateRow j.r j.h e.y b (j.s.Q/2)).age.val + j.s.Q := by
  have later := lt_of_le_of_ne q.first fun h => q.not_ready f room fresh cost band h.symm on ready
  have old := q.pre.resolve_left later.ne'
  obtain ⟨m,core,clean⟩ := e.refuge band room
  have clear : j.cleanStrip e.y m 1000000000 (seedAt j.s w) a :=
    clean.sub le_rfl le_rfl ((q.order cost).2.trans q.high.1)
  have strip := e.body f old
  have drift := strip.forward_drift core ((seed_date cost).le.trans q.first)
    (q.short.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le)))
    q.back clear
  have row := strip.rows b ⟨(q.order cost).1,le_rfl⟩
  have row' := (e.body f q.high.2.1).rows a ⟨le_rfl,(q.order cost).2⟩
  have mi := Nat.lt_of_succ_lt core.inner.2
  obtain ⟨sz,l,r⟩ := core
  have before := pitch_distance (s:=j.s) (n:=2000000000) row.2.1
    (by omega : j.s.Q/2 < j.s.Q) m mi r l
  have after := pitch_distance (s:=j.s) (n:=j.s.Q/2+2000000000) row'.2.1 mi i on (l.trans le_add_self) (by omega)
  change j.s.process ≤ (stateRow j.r j.h e.y a i).age.val+1 at ready
  exact ⟨later,by omega⟩

end Restart

end Stage.Pending

end
end Gacs.Paper.Frontier
