module

public import Cont.Notsoon
public import Cont.Beyond
public import Cont.Cleared
public import Cont.Budget

/-! **The scene of a birth on dry ground.** x is the target, A the start of the window. No lower damage happens around x over the dates 0 to N.
The strip may end shortly after its last used date E. From F on each base which overlaps x is bare. F, E and the bareness are given here;
`Mine.Openland` finds them on a strip which stays clean for the whole window. The candidate rules enter as `ordered` (R4), `lateSafe` (R5) and
`openLoose`. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control Kept132
open Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot Gacs.Paper.Frontier.WorkBand Gacs.Paper.Frontier.WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section

variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {x z o : ℤ} {A lo : Time} {a N T r₀ F E : ℕ}

structure Wideland (j : Stage (Assembly.receiver.design g) g.val) (x : ℤ) (A lo : Time) (a N T r₀ F E : ℕ) : Prop where
  R4 : ordered j
  R5 : lateSafe j
  LO : openLoose j
  K : 4096 ≤ j.s.plan.K
  R : 10000000000000000 ≤ j.s.plan.R
  wide : 160000000000000000 ≤ j.s.Q
  init : j.startBirth
  G : guarded j.r j.h x A true
  D : Dryzone j x a N lo
  back : lo+2*j.s.high+attribSpan j.s+400*j.s.high ≤ date a r₀
  from₀ : A ≤ date a T
  top : splitEnd j.s (date a E) ≤ A+2*j.s.next.high
  room : E ≤ N
  order : T+tidyN j r₀+4000000000000*(j.s.Q*highN j.s) ≤ F
  long : convN j+shortN j+ripeN j+6000*(j.s.Q*highN j.s) ≤ F
  alt : openN j+3000*(j.s.Q*highN j.s) ≤ T ∨
    ∀ z, x-2*(j.s.next.B:ℤ) ≤ z+j.s.B → z ≤ x+2*(j.s.next.B:ℤ) → ∀ t ≤ date a (3*highN j.s), bare j z t
  empty : ∀ z, |z-x| < (j.s.next.B:ℤ) → ∀ n, F ≤ n → n+warmup j+600*(j.s.Q*highN j.s) ≤ E → bare j z (date a n)

namespace Wideland
variable (S : Wideland j x A lo a N T r₀ F E)
include S

theorem big : 200000000000000*j.s.Q ≤ j.s.U := (period_size S.D.fund S.K).1

theorem ripe : ripeN j+5000000000000000*(j.s.Q*highN j.s) ≤ highN j.s.next := (budget_sharp S.D.fund S.K S.R S.wide).2

/-- The sizes of all spans, in units of X = Q·H. -/
theorem sizes : 160000000000000000*highN j.s ≤ j.s.Q*highN j.s ∧ 0 < highN j.s ∧
    bareN j ≤ 1460000000000000*(j.s.Q*highN j.s) ∧ shortN j+10*highN j.s ≤ 4700000000000000*(j.s.Q*highN j.s) ∧
    tailN j ≤ 2000000000001*(j.s.Q*highN j.s) ∧ endN j = 1346400002000*(j.s.Q*highN j.s) ∧
    earlyN j = 1742400002132*(j.s.Q*highN j.s) ∧ Window.seekN j = 98000000000*(j.s.Q*highN j.s) ∧
    600*(j.s.Q*highN j.s) ≤ ripeN j := by
  have F := S.D.fund
  have one : 160000000000000000*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ S.wide
  refine ⟨one,highN_pos j,bare_size F S.wide,short_time F S.wide,?_,by unfold endN; ring,by unfold earlyN; ring,rfl,?_⟩
  · have e : tailN j = 2000000000000*(j.s.Q*highN j.s)+1000000000008*highN j.s := by unfold tailN splitSpan; ring
    rw [e]
    omega
  · have := Nat.mul_le_mul_right (highN j.s) S.big
    have e1 : 200000000000000*j.s.Q*highN j.s = 200000000000000*(j.s.Q*highN j.s) := by ring
    rw [e1] at this
    have : 600*(j.s.Q*highN j.s) ≤ (j.s.U-j.s.Q)*highN j.s := by
      rw [Nat.sub_mul]; omega
    refine this.trans ?_
    unfold ripeN
    refine le_trans (Nat.mul_le_mul_right _ ?_) le_add_self
    omega

theorem inside {n : ℕ} (h : n ≤ E) : date a n ≤ A+2*j.s.next.high :=
  (date_le.mpr h).trans ((FinishSpan.end_later j.s _).trans S.top)

theorem after {n : ℕ} (h : T ≤ n) : A ≤ date a n := S.from₀.trans (date_le.mpr h)

theorem due : Dryzone j x a E lo := by
  have := S.D.part (r := 0) (n := E) (by have := S.room; omega)
  rwa [Nat.add_zero] at this

theorem support {l : Bool} (bids : ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → bidsAt j o l t) :
    ∀ n, T ≤ n → n ≤ E → Doom.supportedAt j o (date a n) := fun _ h k => (bids _ (S.after h) (S.inside k)).supported

theorem opened (l : x-2*(j.s.next.B:ℤ) ≤ z+j.s.B) (u : z ≤ x+2*(j.s.next.B:ℤ)) :
    openN j+3000*(j.s.Q*highN j.s) ≤ T ∨ ∀ t ≤ date a (3*highN j.s), bare j z t :=
  S.alt.imp id fun h => h z l u

end Wideland
end
end Gacs.Paper.SteadyBirth
