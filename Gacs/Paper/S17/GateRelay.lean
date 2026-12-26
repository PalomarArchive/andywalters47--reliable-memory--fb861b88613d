module

public import Gacs.Paper.S17.GateSource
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

/-! §17.2. An eligible predecessor passes exactly its signed rank on
the original relay. The test includes the farthest required rear. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Chain
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
open Fifteen Gap15 Control.Gate
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {k n l : ℕ} {a b t u : Time}


open Control
namespace Duel
variable (q : Duel j x k a b)
include q


omit q in
/-- A sharp rank moves one pitch farther every pair of high dwells. -/
theorem rank_succ :
    rankAt j a (n+1) = rankAt j a n + 2*j.s.high := by
  unfold rankAt earlierPin
  rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]; rfl

/-- Every following position can read the actual positive timer from
its completed predecessor when the other signals have settled. -/
theorem relay (r : Bool) (l : n+1 ≤ 20)
    (v : Ten.Input Control.Gate.Timer) (armed : 0 < (v.side r).val)
    (late : rankAt j a (n+1) ≤ t) (z : t ≤ b) :
    Control.Gate.eligible (eye j x k r (n+1) t) v := by
  have old : rankAt j a n ≤ t := by rw [rank_succ] at late; exact le_self_add.trans late
  have time : t ∈ Set.Icc a b := ⟨(le_self_add.trans rank_after).trans old,z⟩
  have now := q.earlier_sign r l late z
  have prev := q.earlier_sign r (by omega : n ≤ 20) old z
  have edge := q.fore r (by omega : n ≤ 42) time
  have from₀ : receives (rows (signal j x k r (n+1) t)) r := by
    refine ⟨edge.1,?_,?_⟩
    · change running ((signal j x k r (n+1) t).side r).frozen
      rw [edge.2]
      change running (signal j x k r n t).center.frozen
      have mag := prev.2
      unfold running
      rw [← Int.natCast_natAbs]
      unfold Fourteen.height at mag
      have : Twelve.reach = 63 := rfl
      omega
    change points ((signal j x k r (n+1) t).side r).frozen r
    rw [edge.2]
    exact prev.1.1
  have way (d) (e : receives (rows (signal j x k r (n+1) t)) d) : d = r ∨
      Fourteen.height ((signal j x k r (n+1) t).side r).frozen <
        Fourteen.height ((signal j x k r (n+1) t).side d).frozen :=
    (transmissible (p:=q.measured r) (i:=n+1) (by change n+1+1+delta ≤ 42; unfold delta; omega)
      (le_self_add.trans (show earlierPin j.M a n ≤ t from old)) z d e).imp_right
      fun far => lt_of_le_of_lt (by rw [edge.2]; exact prev.2.le.trans (by omega)) far
  have again := (q.emitter r l time).trans ((congrArg _ (Seventeen.forward _ _
    (fun d => (q.view_sides r (by omega : n+1 ≤ 42) time d).2 (by omega)) from₀ way)).trans
      (propped_ne _ (send_ne _ from₀.2.2)))
  have msg := directed _ _ from₀.2.1 from₀.2.2
  have mag : Fourteen.height ((signal j x k r (n+1) t).side r).frozen = n+1 := by
    rw [edge.2];exact prev.2
  have sig : ((signal j x k r (n+1) t).side r).raise = resolve j x k a r := by
    rw [edge.2];exact prev.1.2
  have live := q.life _ (Nat.lt_of_succ_lt (q.inside r (by omega : n+1 ≤ 44)).2)
  refine ⟨live.live t time,?_,?_,r,now.1.1,.inr ⟨from₀,?_,now.1.2.trans sig.symm,armed⟩⟩
  · rw [again]
    apply pin_equal now.1.1 msg.2
    exact now.2.trans (msg.1.trans (congrArg (·+1) mag)).symm
  · rw [again]
    exact now.1.2.trans sig.symm
  exact now.2.trans (congrArg (·+1) mag).symm

end Duel
end
end Gacs.Paper.Frontier.Stage.Chain

