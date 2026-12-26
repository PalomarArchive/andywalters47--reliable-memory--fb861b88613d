module

public import Gacs.Paper.S17.RidgeCarry

/-! §17.2. A real positive front on a clean column has a last service grant. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
/-- Trace positive Healing back through the last live suffix.
The selected receipt is strictly after the old observation,
not just an apparent pattern on the adjacent pitch. -/
theorem loaded_grant (f : funded j.s) (late : j.M.P.upper ≤ a)
    (first : member j.A x a) (zero : (j.fields.repair (j.h x a)).healing.val = 0)
    (at' : a ≤ t) (test : ∀ w ∈ Set.Icc a t, guard j.M j.h x w true)
    (paid : 0 < (j.fields.repair (j.h x t)).healing.val) :
    ∃ u v dir, a < u ∧ Restored j.A x dir u v t := by
  let P := fun z => 0 < (j.fields.repair z).healing.val
  have old : ¬P (j.h x a) := not_lt.mpr zero.le
  obtain ⟨i,ia,sw,eq,_⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite x a
  obtain ⟨y,w,_,s,h,wt,no,high⟩ := Gap15.enters j.ground.regular.right
    j.ground.regular.finite P sw (ia.trans at') (eq ▸ old) paid
  have aw : a < w := by
    by_contra! bad
    exact old (high a ⟨bad,at'⟩)
  have g := test w ⟨aw.le,wt⟩
  have active := loaded_live (j:=j) (x:=x) (t:=w) (high w ⟨le_rfl,wt⟩)
  have seen : Fifteen.tested j.A ⟨x,w⟩ :=
    ⟨fun _ early => ((late.trans_lt aw).not_ge early).elim,
      fun _ => g⟩
  have occ : j.M.L.present (j.h x y) := by
    rcases prior_live j.A j.ground seen active with ⟨q,_⟩|⟨r,hr,r₀⟩
    · exact ((zero_le.trans_lt aw).ne' q).elim
    have pred₀ : leftValue j.h x w (j.h x y) :=
      ⟨y,h.1,fun _ l₀ d₀ => throughout j.ground.regular.right h l₀.le d₀⟩
    rwa [left_unique pred₀ hr]
  obtain ⟨u,yu,lag,short,same,step⟩ :=
    observation j.ground.tests j.ground.regular.right j.ground.regular.finite s h occ g
  have uw := (lt_add_of_pos_right u (by
    exact div_pos j.M.P.pos (by norm_num) : 0 < j.M.P.lower/4)).trans_le lag
  have held : Gap15.holdsUntil j.A x u w :=
    fun _ h₀ => (throughout j.ground.regular.right h (yu.le.trans h₀.1) h₀.2).trans same.symm
  have prev : ¬P (j.A.h x u) := by rw [same];exact no
  obtain ⟨cold,installed⟩ := paid_wake (j.physical (atTime j.h u) x _ step) prev
    (high w ⟨le_rfl,wt⟩)
  have au : a < u := by
    by_contra! bad
    have prior : (j.A.F (j.A.h x u)).kind = .member := by
      rw [← held a ⟨bad,aw⟩]
      exact first
    exact Kind.noConfusion (prior.symm.trans cold)
  have inactive : ¬(atCell j.A ⟨x,u⟩).kind.live := fun g₀ => g₀.2 cold
  have m : (atCell j.A ⟨x,w⟩).kind = .member := installed
  obtain ⟨dir,grant⟩ := ((j.protocol f).table.inward step held inactive active
    (Or.inr m)).resolve_left (by simp [m])
  refine ⟨u,w,dir,au,uw,short,h.2.1,grant,wt,?_⟩
  intro z win
  exact loaded_member (j:=j) (x:=x) m win.1
    (fun y k => test y ⟨aw.le.trans k.1,k.2.trans win.2⟩)
    (fun y k => high y ⟨k.1,k.2.trans win.2⟩)
end Stage

end
end Gacs.Paper.Frontier
