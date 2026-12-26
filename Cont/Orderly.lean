module

public import Cont.Cleared

/-! **The cells of an arm finish from the far end.** `ordered_all`: the rule `armCut` of the library gives `ordered`. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}

theorem ordered_all (j : Stage p d) : ordered j := by
  intro z a N D i n iQ nN u r clean xu c yu tone
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) (show i < j.s.Q by omega)
  have e := ((mixed_call r k0 kQ (.inl xu) c.live).2.1 xu c).2
  have np : Gap15.near j.A (pt j z (spot j D i)) D = pt j z (spot j D (i+1)) := by rw [pt_near,spot_next]
  have nl : (j.A.F (j.A.h (Gap15.near j.A (pt j z (spot j D i)) D) u)).kind.live := by rw [np]; exact yu.live
  have ad : (j.readControl (pt j z (spot j D i)) u).adjacent D = true :=
    observesSide (j := D) j.issuer (j.ground.regular.legal u) clean (j.ground.letters _ xu.live).1 (j.ground.letters _ nl)
      (p.fits_ink j.n (tone.trans (congrArg (fun y => (atCell j.A ⟨y,u⟩).color) np).symm))
  have sd : ((j.readControl (pt j z (spot j D i)) u).side D).2 = j.data (pt j z (spot j D (i+1))) u := by
    rw [← np]
    exact (Stage.nearby (j := j) (x := pt j z (spot j D i)) (t := u) (i := D) ad).2
  have calm : ¬armWait (j.readControl (pt j z (spot j D i)) u) := fun w =>
    e.2.1 ⟨fun h => Kind.noConfusion ((show (j.readControl (pt j z (spot j D i)) u).center.2.kind = Kind.growth D from xu.1).symm.trans h),.inr w⟩
  have cut := not_not.mp (fun no => calm (.inl ⟨e.1,no⟩)) D xu.1 ad (by rw [sd]; exact yu.1) (by
    change ((j.readControl (pt j z (spot j D i)) u).side D).2.repair.addr.val = (atCell j.A ⟨pt j z (spot j D i),u⟩).addr.val+sign D
    rw [sd,xu.2.1]
    refine Eq.trans yu.2.1 ?_
    rw [spot_next]; ring)
  have cut' : (atCell j.A ⟨pt j z (spot j D (i+1)),u⟩).age.val = j.s.U-1 := by
    refine Eq.trans ?_ cut
    change _ = ((j.readControl (pt j z (spot j D i)) u).side D).2.repair.age.val
    rw [sd]; rfl
  have big := (stages j.s).2
  rw [cut']
  exact Nat.sub_add_cancel (show 1 ≤ j.s.U by omega)

end
end Gacs.Paper.SteadyBirth
