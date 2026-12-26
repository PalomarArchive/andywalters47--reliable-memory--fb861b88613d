module

public import Mine.LipBond
public import Mine.LinkRay
public import Mine.LinkQuick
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

/-! §17.2. Every step of a ray at an interior place is a rung. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fifteen Nineteen Twenty Seventeen
open LipCount
open Fourteen hiding potential height
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x y : ℤ} {t σ : Time} {r : Bool} {C : ℤ}

theorem legal_spot (j : Stage p d) (x : ℤ) (t : Time) : Twelve.legal (spot j x t).toHead :=
  Control.legal_actor (j.cell (j.h x t))

/-- The distance of a member from the centre, by its place. -/
theorem member_dist (m : (spot j x t).kind = .member) :
    centerDist (spot j x t) = |place (spot j x t)-center j.s| := by
  rw [(member_place (legal_spot j x t) m).2.2]; rfl

theorem dist_side {a : ℤ} (r : Bool) (c : ℤ) : |(|a-c|)-(|a+sign r-c|)| ≤ 1 := by
  have h := abs_abs_sub_abs_le (a-c) (a+sign r-c)
  refine h.trans ?_
  rw [show a-c-(a+sign r-c) = -sign r by ring,abs_neg]
  cases r <;> simp [sign]

theorem Linked.rung (h : Linked j x r t σ) (k : Bool) (next : Gap15.near j.A x r = y)
    (ck : guard j.M j.h x t true) (inside : ¬endCell r (spot j x σ).toHead) :
    ∃ b, Rung j x y r k 1 t σ b := by
  have C := h.called ck inside
  obtain ⟨step,matched,own,other,near⟩ := link_static (legal_spot j x σ)
    (legal_spot j (Gap15.near j.A x r) σ) h.sib inside
  obtain ⟨b,q⟩ := h.seen
  have live := h.live
  have start := h.sib.1
  have livey := h.sib.2.1
  subst next
  refine ⟨b,q,live,livey,⟨fun m n => ?_,fun m n => ?_,fun m n => ?_,fun _ => C.near⟩,matched,own,
    fun _ => near,fun m n => (other m n).symm,start,?_,fun m n => (C.turn m n).2⟩
  · by_cases c : (spot j x σ).kind = .member
    · exact LipCount.Close.ahead (C.both c n).2 k le_rfl
    refine zero_ahead (C.turn c m).2 (other c n).1 ?_ le_rfl
    rw [member_dist m,member_dist n,C.place,step]
    exact dist_side r _
  · by_cases c : (spot j x σ).kind = .member
    · exact (C.own c n).2.1
    exact (C.turn c m).2
  · by_cases c : (spot j x σ).kind = .member
    · exact absurd (C.both c n).1 m
    exact (other c n).1
  intro m
  by_cases n : (spot j (Gap15.near j.A x r) σ).kind = .member
  · exact (C.both m n).1
  exact (C.own m n).1

theorem Tipped.rung {k : Bool} (h : Tipped j x r k C t σ) (next : Gap15.near j.A x r = y) :
    ∃ b, Rung j x y r k C t σ b := by
  obtain ⟨b,q⟩ := h.seen
  have mx : (spot j x t).kind = .member := h.kind
  have m₁ : (spot j x σ).kind = .member := h.pair.1.1
  have m₂ : (spot j (Gap15.near j.A x r) σ).kind = .member := h.pair.2.1
  have live {z : Cell j.s} (m : z.kind = .member) : z.kind.live := by rw [m]; trivial
  have ahead := h.ahead
  have pair := h.pair
  subst next
  exact ⟨b,q,live mx,live m₂,⟨fun _ _ => ahead,fun _ n => absurd m₂ n,fun n => absurd mx n,
    fun n => absurd ⟨mx,m₂⟩ n⟩,fun _ _ => pair,fun _ n => absurd m₂ n,fun n => absurd ⟨m₁,m₂⟩ n,
    fun n => absurd m₁ n,live m₁,fun _ => mx,fun n => absurd m₁ n⟩
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.Linked.rung
