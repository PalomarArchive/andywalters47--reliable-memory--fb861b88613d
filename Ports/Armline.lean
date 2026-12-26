module

public import Ports.Span
public import Channel.Fillages

/-! CLAUDE_1, 24 December 2026. §21.4. **The filled gap is one arm** in the sense of the mail, from either side and in either direction. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
open Cradle.Glass
open Gacs.Paper.SteadyBirth (Rowpair highN)
set_option maxRecDepth 4400
set_option exponentiation.threshold 6000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {x o y : ℤ} {c gap i : ℕ} {lo S L H t : Time} {k mine : Bool} {A : ℤ}

/-- The rows stand before the sample. -/
theorem _root_.Gacs.Paper.SteadyBirth.Rowpair.before (G : Rowpair j x o y c lo S L H) : S ≤ L := le_self_add.trans G.lead

/-- A cell of a row has the color of the row. -/
theorem row_ink {n : ℕ} (row : Nineteen.cohort j.r j.h o t) (on : n < j.s.Q) : (j.data (Nineteen.place j.s o n) t).core.val.color = rowHue j o t :=
  (same_color row.1.1 on).trans (same_color row.1.1 (ink_on (Ribbon.receiver305 g) j)).symm

/-- A channel cell of the arm has all five properties. -/
theorem arm_of (cell : ∀ i, j.s.Q ≤ i → i < j.s.Q+c → ∀ t ∈ Set.Icc L H,
      (∃ b, (j.data (lineAt j.s k mine o c gap i) t).kind = .channel b) ∧ Ballot.ageAt j (lineAt j.s k mine o c gap i) t < j.s.process ∧
      ((j.data (lineAt j.s k mine o c gap i) t).core.val.addr.val:ℤ) = Live.Mail.place j.s k (if mine then (i:ℤ)-(j.s.Q+c) else i) ∧
      (j.data (lineAt j.s k mine o c gap i) t).core.val.color = rowHue j (if mine then landAt j.s k o c gap else o) t) :
    OneArm j k mine o c gap L H := by
  refine ⟨fun i i0 i1 t ht => ?_,fun i i0 i1 t ht => (cell i i0 i1 t ht).2.1,fun i i0 i1 t ht => (cell i i0 i1 t ht).2.2.1,fun i i0 i1 t ht => ?_,
    fun i i0 i1 t ht => (cell i i0 i1 t ht).2.2.2⟩
  · obtain ⟨b,e⟩ := (cell i i0 i1 t ht).1
    change (j.data (lineAt j.s k mine o c gap i) t).kind.live
    rw [e]
    exact ⟨by simp,by simp⟩
  · obtain ⟨b,e⟩ := (cell i i0 i1 t ht).1
    change (j.data (lineAt j.s k mine o c gap i) t).kind ≠ _
    rw [e]
    simp

/-- The colony on the right: the right arm of the task's own row fills the gap. -/
theorem own_right (G : Rowpair j x x o c lo S L H) (at' : o = x+(((j.s.Q:ℤ)+c)*j.s.B+gap))
    (work : ∀ t, L ≤ t+4000000000*((j.s.Q*highN j.s:ℕ):Time) → t ≤ H → c+2 ≤ heightAt j x (j.s.Q-1) t ∧ heightAt j x (j.s.Q-1) t ≤ j.s.compute) :
    OneArm j false true o c gap L H := by
  refine arm_of fun i i0 i1 t ht => ?_
  obtain ⟨m,hm⟩ : ∃ m, i+m+1 = j.s.Q+c := ⟨j.s.Q+c-i-1,by omega⟩
  have hm' : (i:ℤ) = j.s.Q+c-m-1 := by omega
  have spot : lineAt j.s false true o c gap i = x+((j.s.Q:ℤ)+m)*j.s.B := by
    unfold lineAt
    simp only [Bool.false_eq_true,ite_false,ite_true,show ¬i < j.s.Q by omega]
    rw [at',hm']; ring
  have r := G.right_all work ht.1 ht.2 m (by omega) spot
  have tone := (G.right_ink work ht.1 ht.2 m (by omega) spot).trans (row_ink (G.rowE t (G.before.trans ht.1) ht.2) (by have := G.few; omega))
  refine ⟨⟨_,r.1⟩,r.2.1,r.2.2.trans ?_,tone.trans (congrArg (rowHue j · t) (by unfold landAt; simp only [Bool.false_eq_true,ite_false,ite_true]; rw [at']; ring))⟩
  unfold Live.Mail.place
  simp only [Bool.false_eq_true,ite_false,ite_true]
  omega

/-- The colony on the left while it works: its own right arm fills the gap. -/
theorem other_right (G : Rowpair j x o y c lo S L H)
    (work : ∀ t, L ≤ t+4000000000*((j.s.Q*highN j.s:ℕ):Time) → t ≤ H → c+2 ≤ heightAt j o (j.s.Q-1) t ∧ heightAt j o (j.s.Q-1) t ≤ j.s.compute) :
    OneArm j true false o c gap L H := by
  refine arm_of fun i i0 i1 t ht => ?_
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le i0
  have spot : lineAt j.s true false o c gap (j.s.Q+m) = o+((j.s.Q:ℤ)+m)*j.s.B := by
    unfold lineAt
    simp only [Bool.false_eq_true,ite_false,ite_true,show j.s.Q+m < j.s.Q+c by omega]
    push_cast; ring
  have r := G.right_all work ht.1 ht.2 m (by omega) spot
  have tone := (G.right_ink work ht.1 ht.2 m (by omega) spot).trans (row_ink (G.rowE t (G.before.trans ht.1) ht.2) (by have := G.few; omega))
  refine ⟨⟨_,r.1⟩,r.2.1,r.2.2.trans ?_,tone⟩
  unfold Live.Mail.place
  simp only [Bool.false_eq_true,ite_false,ite_true]
  push_cast; ring

/-- The colony on the left after its work: the left arm of the task's own row fills the gap. -/
theorem own_left (G : Rowpair j x o y c lo S L H) (at' : y = o+(((j.s.Q:ℤ)+c)*j.s.B+gap))
    (work : ∀ t, L ≤ t+4000000000*((j.s.Q*highN j.s:ℕ):Time) → t ≤ H → c+2 ≤ heightAt j y 0 t ∧ heightAt j y 0 t ≤ j.s.compute)
    (past : ∀ t, S ≤ t → t ≤ H → ∀ k < j.s.Q, j.s.compute+269*j.s.Q < heightAt j o k t) :
    OneArm j true true o c gap L H := by
  refine arm_of fun i i0 i1 t ht => ?_
  obtain ⟨m,hm⟩ : ∃ m, i+m+1 = j.s.Q+c := ⟨j.s.Q+c-i-1,by omega⟩
  have hm' : (i:ℤ) = j.s.Q+c-m-1 := by omega
  have spot : lineAt j.s true true o c gap i = y-((m:ℤ)+1)*j.s.B := by
    unfold lineAt
    simp only [ite_true,show ¬i < j.s.Q by omega,ite_false]
    rw [at',hm']; ring
  have r := G.left_all work past ht.1 ht.2 m (by omega) spot
  have tone := (G.left_ink work past ht.1 ht.2 m (by omega) spot).trans (row_ink (G.rowR t (G.before.trans ht.1) ht.2) (by have := G.few; omega))
  refine ⟨⟨_,r.1⟩,r.2.1,r.2.2.trans ?_,tone.trans (congrArg (rowHue j · t) (by unfold landAt; simp only [ite_true]; rw [at']; ring))⟩
  unfold Live.Mail.place
  simp only [ite_true]
  omega

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.own_right
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.other_right
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.own_left
