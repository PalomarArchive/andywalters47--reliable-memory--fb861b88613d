module

public import Gacs.Paper.Control.Maintain
public import Gacs.Paper.Control.Survivor

/-! §21.3 → §21.4. Remaining Die and Finish reserves of the actual sender and the first new germ. Count committed writes, including any one already in flight at the beginning of the race. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level} {i : Input (S s)} {d : D s} {n m : ℕ}

/-- The two possible independent causes of immediate loss. An
undoomed member is not retired at a wrap. All other letters
used in the race have explicit room before the cut. -/
def reserve (x : D s) (n : ℕ) :=
  x.kind.live ∧ n < Fourteen.left x.death ∧
    ((x.kind = .member ∧ x.core.val.doomed = false) ∨ x.core.val.age.val + n < s.U)

theorem reserve.weaken (a : reserve d n) (k : m ≤ n) : reserve d m := by
  refine ⟨a.1,k.trans_lt a.2.1,?_⟩
  exact a.2.2.imp_right (fun e => by omega)

/-- Any physical erasure pays for 96 further writes, even if its
issuer is one call away from the first death announcement. -/
theorem able.reserve {j : Bool} (b : able d j) : reserve d 96 := by
  obtain ⟨h,g,_,u⟩ := b
  have q := stages s
  have big : 4*s.Q ≤ s.U := by unfold Level.U; omega
  refine ⟨h,?_,u.imp_right (fun r => by omega)⟩
  simp only [Fourteen.left,g,Bool.false_eq_true,ite_false,p₁,p₀]
  omega

theorem reserve.no_cut (e : reserve i.center.2 (n+1))
    (c : atCut i) : i.center.2.kind = .member ∧ i.center.2.core.val.doomed = false := by
  change i.center.2.core.val.age.val = s.U-1 at c
  exact e.2.2.resolve_right (by omega)

/-- A forced short-horizon survival under arbitrary pressure. -/
theorem Follows.covered_live (a : Follows i d) (e : reserve i.center.2 (n+1)) :
    d.kind.live := by
  by_contra bad
  rcases a.loss e.1 bad with ⟨c,t|⟨g,_⟩⟩|last
  · have off := (e.no_cut c).2
    change i.center.2.core.val.doomed = true at t
    rw [off] at t
    contradiction
  · have m := (e.no_cut c).1
    change i.center.2.kind = .germ at g
    rw [m] at g
    contradiction
  have y := (Fourteen.last _ (by decide : 0 < p₁)).1.mp last
  have f := e.2.1
  omega

/-- Neither a fresh Die reset nor a charged call can spend
more than one unit of the sender's capped reserve. -/
theorem Follows.paid_timer (a : Follows i d) (e : reserve i.center.2 (n+1))
    (l : n < 96) : n < Fourteen.left d.death := by
  have h := (a.survivor e.1 (a.covered_live e)).1
  unfold timerOut at h
  split at h
  · have p := Fourteen.drops _ (by decide : 0 < p₁) h
    have k := e.2.1
    omega
  have r := (Option.some.inj h).symm
  rw [r]
  exact l.trans_le (by decide)

/-- A signed correction needs a matched member on each side.
At a gap-facing read the only possible advance is one March. -/
theorem age_limit (m : i.center.2.kind = .member → ¬Seventeen.moves (pulseRead i) i.center.2.depth) :
    (ageOut i).val ≤ i.center.2.core.val.age.val+1 := by
  unfold ageOut
  split
  · rename_i c
    rw [rephase,ite_eq_right (m c.1)]
    exact Nat.le_succ _
  unfold movement marchStep
  dsimp only
  split
  · rename_i r
    rw [(plus_age r.2.2.1).1]
    exact le_rfl
  exact Nat.le_succ _

/-- One committed live switch reduces the reserve by at
most one and preserves kind for this short race. -/
theorem Follows.spend (a : Follows i d) (e : reserve i.center.2 (n+1))
    (l : n < 96)
    (m : i.center.2.kind = .member → ¬Seventeen.moves (pulseRead i) i.center.2.depth) :
    reserve d n ∧ d.kind = i.center.2.kind := by
  have live := a.covered_live e
  have y : d.core.val.toHead = (change i).core.val.toHead := a.head live.1
  have ages := congrArg Head.age y
  have doom := congrArg Head.doomed y
  have size := stages s
  have big : s.stop+4*s.Q = s.U := rfl
  refine ⟨⟨live,a.paid_timer e l,?_⟩,?_⟩
  · rcases (a.survivor e.1 live).2 with ⟨_,h⟩|⟨_,_,h⟩
    · rw [h] at ages doom
      change d.core.val.age = ageOut i at ages
      change d.core.val.doomed =
        if decision i then i.center.2.result.doomed else headDoom i at doom
      rw [ages]
      have inc := age_limit m
      by_cases v : decision i
      · have eq : i.center.2.core.val.age.val = s.process := v.1
        right; omega
      by_cases active : doomPhase s (cells i).center.age.val
      · have enough : i.center.2.core.val.age.val+7*s.Q ≤ s.U := active.2.2
        have sz := size.1
        right; omega
      rcases e.2.2 with ⟨g,b⟩|b
      · left
        rw [a.kind,h,doom,ite_eq_right v]
        exact ⟨g,headDoom_false i ((retained i active).trans b)⟩
      right; omega
    rw [h] at ages
    change d.core.val.age = zeroAge s at ages
    right
    rw [ages]
    change 0+n < s.U
    omega
  rw [a.kind]
  rcases (a.survivor e.1 live).2 with ⟨_,h⟩|⟨c,_,h⟩
  · rw [h]; rfl
  rw [h,(e.no_cut c.1).1]
  rfl

/-- An exposed face with no adjacent member cannot take
a pending correction, even with arbitrary stored depth. -/
theorem no_correction {j : Bool}
    (gap : i.adjacent j = true → (i.side j).2.kind ≠ .member) :
    ¬Seventeen.moves (pulseRead i) i.center.2.depth := by
  rintro ⟨_,_,_,_,a,_⟩
  exact gap (a j).1 (a j).2.that.1

end
end Gacs.Paper.Control
