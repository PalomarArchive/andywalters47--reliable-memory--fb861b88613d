module

public import Gacs.Paper.Frontier.TraverseBadge

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace Traverse
open Control Stage
set_option maxHeartbeats 820000
variable {s : Level} {c : Ten.Input (S s)} {d : D s} {e : Edit s} {i : Bool}

theorem noReverse (m : c.center.2.kind = .member →
    ¬Seventeen.moves (pulseRead c) c.center.2.depth) :
    c.center.2.core.val.age.val ≤ (ageOut c).val := by
  unfold ageOut
  split
  · rename_i h
    rw [rephase,ite_eq_right (m h.1)]
    exact le_rfl
  unfold movement marchStep
  dsimp only
  split
  · rename_i r
    rw [(plus_age r.2.2.1).1]
    exact Nat.le_succ _
  exact le_rfl

/-- A short observed run does not turn a repairer into a grower,
or an early extender into a late grower. Use the address modulo
the colony width, so even a member Finish preserves the side test. -/
def record (v : D s) (i : Bool) (n : ℕ) (d : D s) :=
  Control.reserve d (48-n) ∧
  (slotInside v (!i) ↔ slotInside d (!i)) ∧
  (v.core.val.age.val ≤ Gap15.stopAt s →
    v.core.val.age.val ≤ d.core.val.age.val ∧ d.core.val.age.val ≤ v.core.val.age.val+n)

theorem recordStep {v : D s} {n : ℕ} (k : n+1 < 40) (old : record v i n c.center.2)
    (act : Follows c d) (m : c.center.2.kind = .member →
    ¬Seventeen.moves (pulseRead c) c.center.2.depth) :
    record v i (n+1) d := by
  have r := old.1
  rw [show 48-n = 48-(n+1)+1 by omega] at r
  obtain ⟨paid,kind⟩ := act.spend r (by omega) m
  have a : d.core.val.toHead = (change c).core.val.toHead := act.head paid.1.1
  have x := congrArg Head.addr a
  have age := congrArg Head.age a
  refine ⟨paid,old.2.1.trans ?_,?_⟩
  · have matchAddr : index d.core.val.toHead = index c.center.2.core.val.toHead := by
      unfold index
      rw [x]
      rcases (act.survivor old.1.1 paid.1).2 with ⟨_,h⟩|⟨_,_,h⟩
      · rw [h];rfl
      rw [h]
      change index c.center.2.core.val.toHead % (s.Q:ℤ) = index c.center.2.core.val.toHead
      exact Int.emod_emod ..
    unfold slotInside endCell
    rw [matchAddr,kind]
  intro low
  obtain ⟨first,last⟩ := old.2.2 low
  rcases (act.survivor old.1.1 paid.1).2 with ⟨_,h⟩|⟨done,_,_⟩
  · rw [h] at age
    change d.core.val.age = ageOut c at age
    rw [age]
    exact ⟨first.trans (noReverse m),(age_limit m).trans (Nat.succ_le_succ last)⟩
  have endAge : c.center.2.core.val.age.val = s.U-1 := done.1
  have margin := (stopRoom _ low).2
  omega

theorem sameBadge {v : D s} {n : ℕ} (wide : Gap15.funded s) (k : n < 40)
    (path : record v i n d) {b g : Option Bool} (before : badge v i b) (after : badge d i g) :
    b = g := by
  have space : s.compute + 40 ≤ Gap15.growAt s := by
    have size := Nat.mul_le_mul_right s.Q wide
    unfold Gap15.shrinkAges Gap15.expandAges at size
    have sz := stages s
    have := wide.fit.1
    omega
  cases b with
  | none =>
    cases g with
    | none => rfl
    | some => exact (after.1 (path.2.1.mp before)).elim
  | some k' =>
    cases g with
    | none => exact (before.1 (path.2.1.mpr after)).elim
    | some v' =>
      obtain ⟨lo,hi⟩ := path.2.2 before.2.1
      have l := before.2.2
      have r := after.2.2
      cases k' <;> cases v' <;> simp at l r ⊢ <;> omega

end Traverse

end
end Gacs.Paper.Frontier
