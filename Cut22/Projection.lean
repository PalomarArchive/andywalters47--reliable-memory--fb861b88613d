module

public import Cut22.Strip
public import Finish.RowOn

@[expose] public section

namespace Gacs.Paper.Contested
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z i : ℤ} {a N n u v w r : ℕ} {c : Bool}

namespace StripOn
variable (s : StripOn j z a N n c)


theorem pay (act : s.step i u w) (x : s.live u i) (y : s.live w i) :
    s.price w i = s.price u i ∨ (s.price w i = 0 ∧ ¬s.marked w i ∧
    (i < 109-1 → s.price u (i+1) ≤ s.price u i ∧ ∀ r, u ≤ r+highN j.s → r ≤ u → s.bond r i) ∧
    (0 < i → s.price u (i-1) ≤ s.price u i ∧ ∀ r, u ≤ r+highN j.s → r ≤ u → s.bond r (i-1))) := by
  have inside := act.1
  have both := s.internal inside
  rw [s.price_eq inside,s.price_eq inside]
  rcases s.win.load_rule (s.zone inside) act.2 x.2 y.2 with same|⟨z,m,side⟩
  · exact .inl same
  refine .inr ⟨z,fun q => m q.2,?_,?_⟩
  · intro k
    obtain ⟨le,all⟩ := side true both.2
    rw [s.price_eq (by omega : 0 ≤ i+1 ∧ i+1 < 109),s.up]
    exact ⟨le,fun r l h => ⟨by omega,all r l h⟩⟩
  intro k
  obtain ⟨le,all⟩ := side false both.1
  rw [s.price_eq (by omega : 0 ≤ i-1 ∧ i-1 < 109),s.down]
  exact ⟨le,fun r l h => ⟨by omega,by rw [s.down];exact all r l h⟩⟩

theorem washed (act : s.step i u w) (x : s.live u i) (y : s.live w i) (p : s.marked u i) (q : ¬s.marked w i) :
    (i < 109-1 → s.bond u i ∧ s.price u (i+1) ≤ s.price u i) ∧
    (0 < i → s.bond u (i-1) ∧ s.price u (i-1) ≤ s.price u i) := by
  have inside := act.1
  have both := s.internal inside
  have clear := s.win.clean_rule (s.zone inside) act.2 x.2 y.2 p.2 fun m => q ⟨inside,m⟩
  rw [s.price_eq inside]
  constructor
  · intro k
    obtain ⟨b,le⟩ := clear true both.2
    rw [s.price_eq (by omega : 0 ≤ i+1 ∧ i+1 < 109),s.up]
    exact ⟨⟨by omega,b⟩,le⟩
  intro k
  obtain ⟨b,le⟩ := clear false both.1
  rw [s.price_eq (by omega : 0 ≤ i-1 ∧ i-1 < 109),s.down]
  exact ⟨⟨by omega,by rw [s.down];exact b⟩,le⟩

theorem died (act : s.step i u w) (x : s.live u i) (y : ¬s.live w i) :
    (i ≤ 109-1 ∧ ¬s.bond u i) ∨ (0 ≤ i ∧ ¬s.bond u (i-1)) := by
  have inside := act.1
  have zone := s.zone inside
  have stop := act.2.stop
  obtain ⟨dir,_,openAt⟩ := s.win.dead (by omega) act.2.low act.2.high (by omega) act.2.call x.2 fun q => y ⟨inside,q⟩
  cases dir
  · exact .inr ⟨inside.1,fun b => openAt (by have t := b.2;rw [s.down] at t;exact t)⟩
  exact .inl ⟨by omega,fun b => openAt b.2⟩

/-- A grant actually crosses both the child and rear links in the retained interval. -/
theorem born (act : s.step i u w) (x : ¬s.live u i) (y : s.live w i) :
    ¬s.marked w i ∧ (∀ r, u ≤ r+highN j.s → r ≤ u → ¬s.live r i) ∧
    ((s.fromWest w i ∧ s.price w i = s.price u (i-1)+1 ∧ s.price u (i-1) < Erosion.top ∧
        ¬s.marked u (i-1) ∧ s.bond w (i-1) ∧
        (∀ r, u ≤ r+highN j.s → r ≤ u+4*highN j.s → r ≤ N → s.bond r (i-2)) ∧
        (0 < s.price u (i-1) → w+2*highN j.s ≤ N → s.marked (w+2*highN j.s) (i-1))) ∨
      (¬s.fromWest w i ∧ s.price w i = s.price u (i+1)+1 ∧ s.price u (i+1) < Erosion.top ∧
        ¬s.marked u (i+1) ∧ s.bond w i ∧
        (∀ r, u ≤ r+highN j.s → r ≤ u+4*highN j.s → r ≤ N → s.bond r (i+1)) ∧
        (0 < s.price u (i+1) → w+2*highN j.s ≤ N → s.marked (w+2*highN j.s) (i+1)))) := by
  have inside := act.1
  have zone := s.zone inside
  obtain ⟨dir,b,side,num,small,clear,link,rear,later⟩ :=
    s.win.birth_rule zone act.2 (fun p => x ⟨inside,p⟩) y.2
  have uw := act.2.call.lt
  have stop := act.2.stop
  have wN : warmup j+w ≤ warmup j+N := by omega
  have uN : warmup j+u ≤ warmup j+N := by omega
  have behind := s.win.rear_span (by unfold mate;split <;> omega) b.low b.high
    (by unfold warmup;omega) uN b.donor b.gives b.sign (warmup j+u) (by omega) (by omega) uN
  have edges := birth_inside s.band s.blank inside.1 inside.2 uN wN rfl y.2 b.donor b.gives behind
  refine ⟨fun q => b.plain q.2.2,fun r l h q => b.empty (warmup j+r) (by omega) (by omega) q.2,?_⟩
  rw [s.price_eq inside]
  cases dir
  · have atRear : edge (mate i false) false = i-2 := by simp [edge,mate];ring
    have inner : edge i false = i-1 := rfl
    rw [atRear,inner] at edges
    have loc : 0 ≤ i-1 ∧ i-1 < 109 := by omega
    have rearEdge : edge (mate (s.ix i) false) false = s.ix i-2 := by simp [edge,mate];ring
    left
    rw [s.price_eq loc,s.down]
    refine ⟨⟨inside,side.mp rfl⟩,num,small,fun q => clear ?_,⟨edges.1,?_⟩,fun r l h e =>
      ⟨edges.2,?_⟩,fun pos e => ⟨loc,?_⟩⟩
    · have m := q.2; rw [s.down] at m; exact m
    · rw [s.down]; exact link
    · rw [s.back,←rearEdge]; exact rear r l h e
    · rw [s.down]; exact later pos e
  have loc : 0 ≤ i+1 ∧ i+1 < 109 := by
    change (0 ≤ i ∧ i < 108) ∧ (0 ≤ i+1 ∧ i+1 < 108) at edges
    omega
  right
  rw [s.price_eq loc,s.up]
  refine ⟨fun q => Bool.noConfusion (side.mpr q.2),num,small,fun q => clear ?_,⟨edges.1,link⟩,
    fun r l h e => ⟨edges.2,?_⟩,fun pos e => ⟨loc,?_⟩⟩
  · have m := q.2; rw [s.up] at m; exact m
  · rw [s.up]; exact rear r l h e
  · rw [s.up]; exact later pos e

end StripOn
end
end Gacs.Paper.Contested
