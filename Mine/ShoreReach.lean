module

public import Mine.ShoreOver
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

/-! The opening for a strike within 22 pitches of an end can always be taken from that end to the far edge of the scar.
Then the strike touches only its inner 21 pitches, so `Snug` holds by the choice of the opening. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false

/-- The opening from an end of the row to the far edge of the scar. -/
structure Reach {p : Design} {d : ℝ} {j : Stage p d} (e : j.RecoveryWindow) (r : Rims j.s) : Prop where
  clear : e.nearClear r
  side : (r.L = 0 ∧ e.scar (r.R-1)) ∨ (r.R = j.s.Q ∧ e.scar r.L)

theorem Reach.edge {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {r : Rims j.s} (h : Reach e r) :
    r.L = 0 ∨ r.R = j.s.Q := h.side.imp And.left And.left

theorem Reach.snug {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {r : Rims j.s} (h : Reach e r)
    (size : 100000000000 ≤ j.s.Q) : e.Snug r := by
  have ends := r.ends
  unfold delta at ends
  constructor
  · intro atL k _ hit
    rcases h.side with ⟨_,last⟩|⟨atR,_⟩
    · have := e.scar_span hit last
      unfold delta at this
      omega
    omega
  intro atR k _ hit
  rcases h.side with ⟨atL,_⟩|⟨_,first⟩
  · omega
  have := e.scar_span first hit
  unfold delta at this
  omega

/-- There is only one such opening. -/
theorem Reach.unique {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {r r' : Rims j.s} (h : Reach e r)
    (h' : Reach e r') (size : 100000000000 ≤ j.s.Q) : r.L = r'.L ∧ r.R = r'.R := by
  have two {r : Rims j.s} (h : Reach e r) {k : ℕ} (on : k < j.s.Q) (hit : e.scar k) :
      r.L ≤ k ∧ k < r.R := by
    have : ¬(k < r.L ∨ r.R ≤ k) := fun o => h.clear k on o hit
    omega
  have a := r.ends
  have b := r'.ends
  have c := r.inside
  have d' := r'.inside
  unfold delta at a b
  rcases h.side with ⟨l,s⟩|⟨l,s⟩ <;> rcases h'.side with ⟨l',s'⟩|⟨l',s'⟩
  · have x := two h' (by omega) s
    have y := two h (by omega) s'
    omega
  · have x := two h' (by omega) s
    omega
  · have x := two h (by omega) s'
    omega
  have le := r.le
  have le' := r'.le
  by_cases on : r.L < j.s.Q
  · by_cases on' : r'.L < j.s.Q
    · have x := two h' on s
      have y := two h on' s'
      omega
    have x := two h' on s
    omega
  by_cases on' : r'.L < j.s.Q
  · have y := two h on' s'
    omega
  omega

/-- It exists for every strike within 22 pitches of an end. -/
theorem locate_reach {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    (active : ∃ k < j.s.Q, e.scar k) (near : ¬offEnds e) : ∃ r, Reach e r := by
  obtain ⟨r,clear,some',short,first,last⟩ := e.near_opening active
  unfold offEnds at near
  push Not at near
  obtain ⟨k,on,hit,far⟩ := near
  have inside := r.inside
  have order := r.le
  unfold Rims.length at some' short
  by_cases left : k < 22
  · have := e.scar_span hit last
    unfold delta at this
    exact ⟨⟨0,r.R,Nat.zero_le _,inside,by unfold delta; omega,fun h => absurd h (lt_irrefl 0)⟩,
      fun m om out => clear m om (by change m < 0 ∨ r.R ≤ m at out; omega),.inl ⟨rfl,last⟩⟩
  have := e.scar_span first hit
  unfold delta at this
  exact ⟨⟨r.L,j.s.Q,by omega,le_rfl,by unfold delta; omega,fun _ h => absurd h (lt_irrefl _)⟩,
    fun m om out => clear m om (by change m < r.L ∨ j.s.Q ≤ m at out; omega),.inr ⟨rfl,first⟩⟩

/-- The other strikes within 22 pitches of an end, for the opening from that end to the far edge of the scar: two still
windows in a row, no member there of a close colony covering the end, and end pitches that have turned if every pair
is joined. -/
def NearReach : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      ¬offEnds e → ¬brink e → ∀ r' : Rims j.s, Reach e r' →
        ∃ n < 1000, e.Still r' a v n ∧ e.Still r' a v (n+1) ∧
          e.EndOver r' (slot j v n+3700*j.s.high) (slot j v (n+2)+3700*j.s.high) ∧
          ¬j.RimLate e.y (slot j v n+3700*j.s.high) (slot j v (n+2)+3700*j.s.high) ∧
          ((∀ t ∈ Set.Icc (j.observeAt (slot j v n) r') (j.warmEnd (slot j v n) r'), ∀ m, m+1 < j.s.Q → joint j.A e.y t m) →
            j.EndTurned e.y r' (j.observeAt (slot j v n) r') (j.warmEnd (slot j v n) r'))

theorem near_over_of_reach (h : NearReach) : NearReachOver := by
  intro g j init e req i v a b r rem tip dark off near
  obtain ⟨r',shape⟩ := locate_reach rem.hitSite off
  exact ⟨r',shape.clear,shape.edge,shape.snug rem.toUrgent.core.size,
    h g j init e req rem tip dark off near r' shape⟩

/-- `actual_of_over` with no clause on the shape of the opening. -/
theorem actual_of_near_reach (work : BayTied) (duel : EndDuel) (tight : NearBrinkArm) (reach : NearReach)
    (c : NearGaps) (d : NearEndSeams) : actualOn ‹_› :=
  actual_of_over work duel tight (near_over_of_reach reach) c d
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_near_reach
