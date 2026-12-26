module

public import Gacs.Paper.Time19.LaterGoal

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending WorkBand
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ}
  {lo hi t v w q r z a u : Time} {pivot : ℕ}

theorem Beat.reload (h : Beat j o w q v) (change : level j o w < level j o v) :
    left j o v = 132 := by
  have move : (march (seenAt j o q) (j.data o w).marchWait).1 ≠ (seenAt j o q).center :=
    (Thirteen.moves _ _).mpr (h.rose change)
  have eq : resumed (seenAt j o q) (j.data o w).marchWait = (j.data o v).marchWait := h.count
  rw [spaced _ _ move] at eq
  exact (congrArg Fin.val eq).symm

theorem Beat.abovePause (h : Beat j o w q v) (high : 65 < left j o w) :
    level j o v = level j o w ∧ left j o v+1 = left j o w := by
  let a := seenAt j o q
  let b := (j.data o w).marchWait
  change 65 < b.val at high
  have pos : b.val ≠ 0 := by omega
  have no : b.val ≠ 1 := by omega
  have act : (march a b).1.age.val = level j o v := h.age
  have count : (resumed a b).val = left j o v := congrArg Fin.val h.count
  have large : ¬ b.val ≤ Seventeen.pause := not_le_of_gt high
  rw [resumed,ite_eq_right (fun p => large p.2.1)] at count
  simp only [march,waitStep,Bool.not_true,pos,no,Bool.false_or,decide_eq_true_eq,
    ite_false,Bool.false_eq_true,false_and] at count act
  exact ⟨act.symm.trans h.previousAge,by change left j o v+1 = b.val;omega⟩

variable {g : Goal} {j : Stage (installed g) g.val}

theorem drops (b : Stretch j o lo hi pivot)
    (warm : lo+2818*j.s.high < w) (stamp : switch j.h o w)
    (next : Seven.nextSwitch j.h o w v) (endAt : v ≤ hi)
    (high : 65 < left j o w) :
    level j o v = level j o w ∧ left j o v+1 = left j o w := by
  obtain ⟨x,q,h⟩ := beat b (warm.trans next.1) endAt next.2.1
  have same : x = w := le_antisymm
    (le_of_not_gt (fun h' => h.next.1.not_ge (next.2.2 _ h' h.stamp)))
    (le_of_not_gt (fun h' => next.1.not_ge (h.next.2.2 _ h' stamp)))
  subst x
  exact h.abovePause high
end
end Gacs.Paper.Frontier.Time19
