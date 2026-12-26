module

public import Gacs.Paper.S17.ScarReverse
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2(2). Recover an actual aligned lower letter on the disputed pitch before the island. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

open Seventeen.Locus
variable {o : ℤ} {r : Bool}

/-- A member of this raw colony has the correct residue at an
actual address of the colony. In particular it is occupied. -/
theorem member_position
    (q : belonging j.A o (Nineteen.place j.s o k) t) (on : k < j.s.Q) :
    atIndex j.r j.h o k t := by
  have base := q.1
  have addr : (atCell j.A ⟨Nineteen.place j.s o k,t⟩).addr.val = (k:ℤ) := by
    change o+(k:ℤ)*j.s.B-
      (atCell j.A ⟨Nineteen.place j.s o k,t⟩).addr.val*j.s.B=o at base
    apply mul_right_cancel₀ (show (j.s.B:ℤ) ≠ 0 by exact_mod_cast (limits j.s).2.1.ne')
    omega
  have live : (atCell j.A ⟨Nineteen.place j.s o k,t⟩).kind.live := by rw [q.2]; trivial
  refine ⟨(j.ground.letters _ live).1,?_⟩
  change (atCell j.A ⟨Nineteen.place j.s o k,t⟩).addr.val % (j.s.Q:ℤ) = (k:ℤ)
  rw [addr,Int.emod_eq_of_lt (by omega) (by omega)]

/-- A real quiet arm of the observed row forces a correct
address at some date of the early one-third. It is harmless
if a nonmember still covered the site at the first trial. -/
theorem paid_presence {u : Time} (f : funded j.s)
    (m : InspectionBand j.r j.h o k r u (RecoveryWindow.inspectEnd j.s u) b) :
    ∃ t, u+j.s.high < t ∧ t ≤ u+100000000000*j.s.high ∧ atIndex j.r j.h o k t := by
  let q := u+2*j.s.high
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have first : u+j.s.high < q :=
    add_lt_add_right (lt_mul_of_one_lt_left pos (by norm_num)) _
  by_cases seen : atIndex j.r j.h o k q
  · exact ⟨q,first,add_le_add_right (mul_le_mul_of_nonneg_right
      (by norm_num : (2:Time) ≤ 100000000000) zero_le) _,seen⟩
  have cost : q+170000*j.s.high+4000000000*j.s.high ≤ u+30000000000*j.s.high := by
    unfold q
    rw [add_assoc,add_assoc,←add_mul,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨v,late,_,hit,slices⟩ := j.recover_at f m first (le_self_add.trans cost) seen
  obtain ⟨w,lo,hi,real⟩ := slices.earlier (j.slice_bound f) hit le_rfl (cost.trans late)
  refine ⟨w,(first.trans_le le_self_add).trans lo,(hi.trans cost).trans ?_,
    member_position real m.addr⟩
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

end Stage

end
end Gacs.Paper.Frontier
