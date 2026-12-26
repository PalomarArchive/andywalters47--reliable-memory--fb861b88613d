module

public import Gacs.Paper.S17.LaneProgress

/-! §16.4 → §20.2. Obtain the lower work-period trace from the actual contact window and the two sentries, including both clipped endpoints. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Fifteen
namespace Stage.Closed
variable {p : Design} {d : ℝ} {j : Stage p d} (e : j.Closed) {side : Bool}

/-- Take the first date with a high reading. All prior dates
retain an unwrapped center clock, both directed pin tests,
and the active member column needed for the duration proof.
The endpoints need not be actual switches. -/
theorem from_flanks (f : Gap15.funded j.s) (quiet : e.free side)
    (date : e.beginWatch ≤ a) (order : a ≤ b) (limit : b+3*j.M.P.upper ≤ e.v)
    (young : e.young_lane side a)
    (early : e.first_contacts side a b) (rim : e.flanks side a b)
    (late : j.s.U ≤ e.reading side b+j.s.Q) :
    Nonempty (Fast j.r j.h j.c j.M e.u e.v) := by
  have low : e.reading side a + j.s.Q < j.s.U := by
    have lim := young.2
    unfold Level.U
    omega
  let P := fun z => (j.A.F z).age.val+j.s.Q < j.s.U
  obtain ⟨v,av,vb,last,seen,pre⟩ := firstExit (P:=P) (x:=e.lane side)
    j.ground.regular.right j.ground.regular.finite order low (not_lt.mpr late)
  have top : j.s.U ≤ e.reading side v+j.s.Q := le_of_not_gt seen
  have end' := (add_le_add_left vb _).trans limit
  have ready : ∀ t ∈ Set.Icc a v, e.Beam side t :=
    fun _ k => e.kept_through f quiet date end' young
      (fun t u => early t ⟨u.1,u.2.trans vb⟩)
      (fun r z l u => rim r z l (u.trans vb)) (fun _ z => pre _ z.1 z.2) k
  obtain ⟨r,cold⟩ := e.cold_lane quiet date end' av.le ready
  have elapsed : j.pinTime a Twelve.reach ≤ v := by
    by_contra! short
    have q : e.reading side v ≤ j.s.Q := (j.pin_age r short.le young.1 young.2).2
    have := (stages j.s).1
    unfold Level.U at top
    omega
  have h := r.during le_self_add elapsed le_rfl
  have q := j.pin_age (r.during le_rfl le_self_add elapsed) le_rfl young.1 young.2
  have first : e.u ≤ j.pinTime a Twelve.reach :=
    (show e.u ≤ e.beginWatch from le_self_add).trans (date.trans le_self_add)
  exact duration first (le_self_add.trans end') h cold last q.2 top

end Stage.Closed

end
end Gacs.Paper.Frontier
