module

public import Ports.Filled

/-! commonLatch on the joint tree, 24 Dec. **The guard recentred on a hit; the cover of an undamaged window.**
A clear task has no strike on its body, but a neighbour may have one in its band. The wide guard and that hit give
a wide guard whose BODY holds the hit (centre moved under the hit): everything in the new padded window is within
the grip of the hit. With it CLAUDE_1's lemmas on a struck body apply to the neighbour unchanged.
`covers_clean`: a window none of whose columns is damaged is covered by every mask (`covers_of` without damage). -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain
noncomputable section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
open Cradle.Glass.Thrust (Between Away)
open Cradle.Glass
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {x o : ℤ} {a v₀ : Time} {scar : Fin 2 → ℕ} {i k l : ℕ}


/-- **The guard recentred.** A hit in the padded window, and any centre whose body holds it. -/
theorem recentre {v : Time} {y c : ℤ} (wide : Twenty.guarded j.r j.h x a true) (hit : hitAt j.s j.L j.h x a true y v)
    (body : y ∈ Ten.I j.s.next.B c false) :
    Twenty.guarded j.r j.h c a true ∧ hitAt j.s j.L j.h c a false y v := by
  refine ⟨?_,body,hit.2⟩
  rintro t act ⟨z,inz,bad⟩
  have pos : (0:ℤ) < j.s.next.B := by exact_mod_cast (limits j.s.next).2.1
  have iy := Ten.in_I.mp body
  change z ∈ Ten.I j.s.next.B c true at inz
  have iz := Ten.in_I.mp inz
  simp only [Bool.false_eq_true,ite_false] at iy
  simp only [ite_true] at iz
  let U := Eleven.size j.s.plan.large (j.s.n+1)
  let D := Ten.damage j.L.L.bad j.h
  have big : marked j.s j.L j.h z t := (marked_iff j.r j.h z t).mp bad
  have m : ¬marked j.s j.L j.h y v := fun k =>
    wide v hit.2.1 ⟨y,hit.1,(marked_iff j.r j.h y v).mpr k⟩
  have here : Ten.point y v ∈ D := (Ten.damage_iff ..).mpr hit.2.2
  have touched : Ten.link U (Ten.point y v) (Ten.point z t) := by
    change Restore.near (Ten.grip (j.s.next.B:ℤ)) y z ∧ Ten.within (5*(j.s.next.high:ℝ)) (-(v:ℝ)) (-(t:ℝ))
    refine ⟨by unfold Restore.near Ten.grip; omega,?_⟩
    obtain ⟨l,r⟩ := act
    obtain ⟨l',r'⟩ := hit.2.1
    rify at l r l' r'
    constructor <;> linarith only [l,r,l',r']
  exact Ten.linkedDeletion _ _ _ _ _ here m touched big

/-- A centre for a hit in the band of `o`: its body holds the hit, and `o` is within two bodies of it. -/
theorem centre_of {y : ℤ} (band : Stage.reach j o y) :
    ∃ c : ℤ, y ∈ Ten.I j.s.next.B c false ∧ |o-c| ≤ 2*(j.s.next.B:ℤ) := by
  have pos : (0:ℤ) < j.s.next.B := by exact_mod_cast (limits j.s.next).2.1
  unfold Stage.reach at band
  refine ⟨y-(j.s.next.B:ℤ)/2,Ten.in_I.mpr (by simp only [Bool.false_eq_true,ite_false]; omega),?_⟩
  rw [abs_le]
  omega

/-- **An undamaged window is covered** by every mask of the edge. -/
theorem covers_clean {e : j.RecoveryWindow} (zero : scar 0 = 0) (all : ∀ k, ¬bad e k) : Covers e scar := by
  let A := Ribbon.receiver305 g
  let W := 54*j.s.P
  have sz : 2*radius + 60 ≤ W := size A.scale A.margins.smallGap
  have pos : 0 < W := by omega
  have usd : 11*((checks j.s + 8)*W) ≤ 2*j.s.Q := Recover.packed j.s A.scale A.width
  have huge : 100000000000 ≤ j.s.Q := wideQ j
  refine ⟨zero,?_⟩
  intro p away hp bit hbit
  change bit < W at hbit
  have far : 2 ≤ p := by
    have left : ¬(scar 0 ≤ p ∧ p < scar 0+2) := away 0
    rw [zero] at left
    omega
  have low := Nat.mul_le_mul_left W far
  have high := Nat.mul_le_mul_right W (show p+1 ≤ checks j.s+8 from hp)
  rw [Nat.mul_two] at low
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm p] at high
  have rad : radius = 1000000063 := rfl
  have mid : inside j.s (W*p+bit) radius := by
    unfold Stage.inside
    omega
  refine ⟨mid,?_⟩
  intro k near w date
  by_contra badAt
  exact all k ⟨(around.inner mid near).2.trans' (Nat.lt_succ_self k),w,date,badAt⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain.recentre
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain.centre_of
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain.covers_clean
