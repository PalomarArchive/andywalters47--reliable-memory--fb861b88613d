module

public import Gacs.Paper.S17.Recoil
public import Gacs.Paper.Gap15.Entry

/-! 17.2 → Crossing.steady. Observe the actual last grant
after a member loss, allowing more than one temporary return.
The physical read after the loss prevents a marked parent
from supplying that grant a second time. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Ingress near Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ}
    {d t u v b : Time} {f : Gap15.Fields A} {j : Bool}

/-- A genuine activation on the tested site followed by an
uninterrupted member life through the observation. -/
structure Restored (A : Scene s S D) (x : ℤ) (j : Bool) (u v b : Time) : Prop where
  before : u < v
  short : v < u+A.M.P.upper
  started : switch A.h x v
  born : Ingress A x u v j
  ordered : v ≤ b
  held : ∀ y ∈ Set.Icc v b, member A x y

/-- A member seen after an absent state was served by one
of the actual neighbors, strictly after the missing switch.
This follows from the same young nonmember condition as
for the first grant. No permanence of the first is assumed. -/
theorem regrant (a : Ground A) (p : Gap15.Table A) (test : FrontTests A x d t)
    (no : young A x d t) (b₀ : switch A.h x d) (m : ¬member A x d)
    (e : d ≤ b) (k : b ≤ t) (h : member A x b) :
    ∃ u v j, d < u ∧ Restored A x j u v b := by
  obtain ⟨i,v,l,w,o,late,old,life⟩ := Gap15.enters a.regular.right a.regular.finite
    (fun z => (A.F z).kind = .member) b₀ e m h
  have vb := l.trans_lt o.1
  have z := test.test _ (Or.inl rfl) v (vb.trans_le le_self_add) (late.trans k)
  have m₀ : (atCell A ⟨x,v⟩).kind = .member := life _ ⟨le_rfl,late⟩
  have y : (atCell A ⟨x,v⟩).kind.live := by rw [m₀]; trivial
  have occ : A.M.L.present (A.h x i) := by
    rcases Fifteen.prior_live A a z.1 y with ⟨q,_⟩|⟨r,hr,r₀⟩
    · exact ((zero_le.trans_lt vb).ne' q).elim
    have pred₀ : leftValue A.h x v (A.h x i) :=
      ⟨i,o.1,fun _ l₀ d₀ => throughout a.regular.right o l₀.le d₀⟩
    rwa [left_unique pred₀ hr]
  obtain ⟨u,iu,lag,short,eq,step⟩ := observation a.tests a.regular.right a.regular.finite
    w o occ z.2
  have uv := (lt_add_of_pos_right u (by
    exact div_pos A.M.P.pos (by norm_num) : 0 < A.M.P.lower/4)).trans_le lag
  have held : Gap15.holdsUntil A x u v :=
    fun _ h => (throughout a.regular.right o (iu.le.trans h.1) h.2).trans eq.symm
  have du := l.trans_lt iu
  have miss : ¬member A x u := by unfold member; rw [eq]; exact old
  have cap := no u du.le (uv.le.trans (late.trans k)) miss
  have inactive : ¬(atCell A ⟨x,u⟩).kind.live := by
    intro l₀
    rcases p.switch _ _ (Gap15.Table.vertical step l₀ y) with b₁|b₁
    · exact miss (b₁.1.trans m₀)
    exact (cap l₀).ne (Fifteen.finish_survives b₁ y).1
  obtain ⟨j,grant⟩ := (p.inward step held inactive y (Or.inr m₀)).resolve_left (by simp [m₀])
  exact ⟨u,v,j,du,uv,short,o.2.1,grant,late,life⟩

/-- A continuously marked former parent cannot be the payer
of the returning member, even if the rival grant was not
the first attempted replacement. -/
theorem opposite_grant (a : Ground A) (p : Protocol f) (test : FrontTests A x d t)
    (no : young A x d t) (b₀ : switch A.h x d) (m : ¬member A x d)
    (e : d ≤ b) (k : b ≤ t) (h : member A x b)
    (r : ∀ y ∈ Set.Icc d b, decayAt f (near A x j) y) :
    ∃ u v, d < u ∧ Restored A x (!j) u v b := by
  obtain ⟨u,v,i,w,g⟩ := regrant a p.table test no b₀ m e k h
  by_cases z : i = j
  · subst i
    have charge := (g.born.issued (g.held _ ⟨le_rfl,g.ordered⟩) p.heal).2.2.1
    have flag := r _ ⟨w.le,g.before.le.trans g.ordered⟩
    unfold decayAt at flag
    rw [charge.2.2.2.2.1] at flag
    contradiction
  have eq : i = !j := by cases i <;> cases j <;> simp_all
  rw [eq] at g
  exact ⟨u,v,w,g⟩

end
end Gacs.Paper.Seventeen
