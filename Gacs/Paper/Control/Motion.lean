module

public import Gacs.Paper.Control.Maintain
public import Gacs.Paper.Control.Survivor

/-! The §§15.16 and 16.3 traceback steps consume actual switch restrictions. The parent argument for 17.2 consumes the same old frozen mark and both old neighboring ages. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level} {i : Input (S s)} {d : D s}

/-- A live Finish has exactly the wrap, member conversion and reset of 19.12.
No surviving Channel goes through this branch. -/
theorem final_fields (l : i.center.2.kind.live) (e : ending i) (q : ¬terminal i) :
    liveFinish (cells i).center (finishCore i).val := by
  refine ⟨e.1,?_⟩
  unfold finishPiece
  split
  · exact False.elim (q (by assumption))
  have c : (cells i).center.kind = .germ ∨ (∃ j, (cells i).center.kind = .growth j) ∨
      (cells i).center.kind = .member ∨ ¬i.center.2.kind.live := by
    have u := e.2.2.1
    change i.center.2.kind = .germ ∨ (∃ j, i.center.2.kind = .growth j) ∨
      i.center.2.kind = .member ∨ ¬i.center.2.kind.live
    cases b : i.center.2.kind with
    | channel j => exact False.elim (u ⟨j,b⟩)
    | _ => simp [Kind.live]
  change (if (cells i).center.kind = .germ ∨ ∃ j, (cells i).center.kind = .growth j then
      Kind.member else (cells i).center.kind,_,_) = (Kind.member,_,_)
  split
  · rfl
  rename_i b
  rcases c with h|h|h|h
  · exact False.elim (b (.inl h))
  · exact False.elim (b (.inr h))
  · rw [h]; rfl
  · contradiction

/-- A change of kind or address between living letters can occur only at the cut. -/
theorem Follows.switch (a : Follows i d) (l : i.center.2.kind.live) (m : d.kind.live) :
    switchesAsPrinted (cells i).center d.repair.toCell := by
  have k := a.head m.1
  rcases (a.survivor l m).2 with ⟨_,t⟩ | ⟨f,q,t⟩
  · rw [t] at k
    left
    exact ⟨(congrArg Head.kind k).symm,(congrArg Head.addr k).symm⟩
  rw [t] at k
  right
  unfold liveFinish
  rw [k]
  exact final_fields l f q

/-- A surviving nonmember can only keep age, take the March increment, or reach zero. -/
theorem Follows.slow (a : Follows i d) (l : i.center.2.kind.live) (m : d.kind.live)
    (h : i.center.2.kind ≠ .member) :
    d.repair.age = (cells i).center.age ∨
    (∃ v : Input (Cell s), ∃ w, v.center = (cells i).center ∧
      d.repair.age = (march v w).1.age) ∨ d.repair.age.val = 0 := by
  have k := a.head m.1
  rcases (a.survivor l m).2 with ⟨_,t⟩ | ⟨_,_,t⟩
  · rw [t] at k
    refine .inr (.inl ⟨cells i,i.center.2.marchWait,rfl,?_⟩)
    rw [k]
    change ageOut i = _
    rw [ageOut,ite_eq_right (fun q => h q.1),movement,marchStep_eq]
    rfl
  rw [t] at k
  exact .inr (.inr (congrArg (fun z => z.age.val) k))

/-- A member at the last age does not acquire Doomed on the cut. -/
theorem Follows.stable (a : Follows i d) (c : i.center.2.kind = .member) (m : d.kind.live)
    (k : atCut i) (b : d.repair.doomed = true) : (cells i).center.doomed = true := by
  have f := a.head m.1
  rw [f] at b
  rcases (a.survivor (by simp [c,Kind.live]) m).2 with ⟨_,t⟩ | ⟨_,_,t⟩ <;> rw [t] at b
  · change (if decision i then _ else headDoom i) = true at b
    have endAge : (cells i).center.age.val = s.U-1 := k
    have n := (stages s).1
    have high : s.U-3*s.Q < (cells i).center.age.val := by
      have : 4*s.Q ≤ s.U := le_add_self
      omega
    rw [ite_eq_right (fun u => u.2.1 k)] at b
    exact (end_retained i high).symm.trans (headDoom_true i b)
  exact b

/-- The old Member issues its real directed Freeze pulse at every continued update. -/
theorem Follows.freeze (a : Follows i d) (c : i.center.2.kind = .member)
    (m : d.kind.live) :
    d.repair.frozen = (propped (lackSide i) (exposedPulse (pulseRead i) i.center.2.thawWait)).pin := by
  obtain ⟨x,rfl⟩ := a.on m.1
  rw [put_repair,← pinWrite_eq]
  change (writeCore i _).val.frozen = _
  simp only [writeCore,c,ite_true,freezeStep]

/-- A surviving frozen member keeps its core except for an authorized signed adjustment. -/
theorem Follows.frozen (a : Follows i d) (c : i.center.2.kind = .member)
    (m : d.kind.live) (f : (cells i).center.frozen.val ≠ 0) :
    (∃ z, Seventeen.moves (pulseRead i) z) ∨ sameCore (cells i).center d.repair.toCell := by
  by_cases y : Seventeen.moves (pulseRead i) i.center.2.depth
  · exact .inl ⟨_,y⟩
  have s₀ := a.survivor (by simp [Kind.live,c]) m
  have t := s₀.2.resolve_right (fun e => f (e.1.2.2.2.1.resolve_right (fun h => e.2.1 (.inl h.2.1))))
  right
  have h := a.head m.1
  rw [t.2] at h
  unfold sameCore
  rw [h]
  refine ⟨rfl,rfl,rfl,?_⟩
  change ageOut i = _
  rw [ageOut,ite_eq_left ⟨c,f⟩,rephase,ite_eq_right y]

end
end Gacs.Paper.Control
