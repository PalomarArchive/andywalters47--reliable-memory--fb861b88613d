module

public import Gacs.Paper.S17.ClockDates
public import Gacs.Paper.S17.FreshLoad

/-! 17.2 → measured writes. Recover the real observations and bound their lag on a merged pair of live columns. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {a b u v t : Time}
    {i j k : ℕ}

/-- A switch uses an actual earlier observation inside its
holding interval, less than one upper dwell before installation. -/
structure PhysicalRead (A : Scene s S D) (x : ℤ) (u t : Time) : Prop where
  before : u < t
  short : t < u + A.M.P.upper
  called : Gap15.producedAt A x u t
  held : ∀ w, u ≤ w → w < t → A.h x w = A.h x u
  stable : ∀ w, u < w → w < t → ¬switch A.h x w

namespace MemberRun
variable (r : MemberRun A x a b)
include r

/-- Two switches of the same occupied column have at least
the lower dwell between them, even with intermediate switches. -/
theorem separated_calls (l : a ≤ u) (e : u < v) (k : v ≤ b)
    (g : switch A.h x u) (f : switch A.h x v) : u + A.M.P.lower ≤ v := by
  obtain ⟨w,p,c,last⟩ := prior r.ground.regular.finite (zero_le.trans_lt e) f
  have h := last u e g
  have live := r.run.occupied _ (l.trans h) (c.1.le.trans k)
  exact (add_le_add_left h _).trans (lower r.ground.tests p c live
    (own_guard _ (r.tests v ⟨l.trans e.le,k⟩)))

/-- The guarded observation for a switch, including a possible
carry from before the beginning of this member interval. -/
theorem read_switch (l : a < t) (e : t ≤ b) (c : switch A.h x t) :
    ∃ u, PhysicalRead A x u t := by
  have g := r.ground
  obtain ⟨w,y,f,_⟩ := prior g.regular.finite (zero_le.trans_lt l) c
  have m := max_lt l f.1
  have old := r.run.occupied _ (le_max_left a w) (m.le.trans e)
  rw [throughout g.regular.right f (le_max_right _ _) m] at old
  obtain ⟨u,wu,k,h,eq,call⟩ := observation g.tests g.regular.right g.regular.finite
    y f old (r.tests t ⟨l.le,e⟩)
  have t₀ := (lt_add_of_pos_right u (div_pos A.M.P.pos (by norm_num) :
    0 < A.M.P.lower/4)).trans_le k
  refine ⟨u,t₀,h,call,fun _ d z => (throughout g.regular.right f
    (wu.le.trans d) z).trans eq.symm,?_⟩
  exact fun j p z q => z.not_ge (f.2.2 j (wu.trans p) q)
end MemberRun

namespace PairGrid
variable (p : PairGrid A.h x y a b)

/-- A change in the stored record on one column between
two successive observation rows is an actual end switch. -/
theorem changes (r : MemberRun A x a b)
    (l : k < p.n) (m : A.h x (p.date (k+1)) ≠ A.h x (p.date k)) :
    switch A.h x (p.date (k+1)) := by
  obtain ⟨u,i,e,c,ne,_⟩ := firstExit (x:=x) (P:=fun v => v = A.h x (p.date k))
    r.ground.regular.right r.ground.regular.finite (p.increasing (Nat.le_succ _)) rfl m
  rcases e.eq_or_lt with h|h
  · rwa [←h]
  exact (ne (p.seen r.ground.regular.right r.ground.regular.finite l i.le h)).elim

/-- The true read can be located in the pair calendar. A switch
is not required at the read itself. -/
theorem actual (r : MemberRun A x a b) (l : k < p.n)
    (m : A.h x (p.date (k+1)) ≠ A.h x (p.date k)) :
    ∃ u, PhysicalRead A x u (p.date (k+1)) := by
  obtain ⟨w,d⟩ := r.read_switch ((p.point l.le).1.trans_lt
    (p.strict _ _ (Nat.lt_succ_self _) l)) (p.point l).2.1 (p.changes r l m)
  exact ⟨w,d⟩

/-- Every intermediate event after the source observation belongs
to the other site. Three such events would exceed the permitted
observation lag, by the actual inter-switch lower bound. -/
theorem two_events (y₀ : MemberRun A y a b)
    (ratio : 2*A.M.P.upper ≤ 3*A.M.P.lower)
    (l : k < p.n) (act : PhysicalRead A x u (p.date (k+1)))
    (before : u < p.date (j+1)) : k ≤ j+2 := by
  by_contra! bad
  have all (r : ℕ) (e : j < r) (z : r ≤ k) : switch A.h y (p.date r) := by
    have a₀ := p.strict 0 r (by omega) (by omega)
    have b₀ := p.strict r p.n (by omega) le_rfl
    rw [p.first] at a₀
    rw [p.last] at b₀
    rcases (p.point (show r ≤ p.n by omega)).2.2 with h|h|h|h
    · exact (a₀.ne' h).elim
    · exact (b₀.ne h).elim
    · exact (act.stable _ (before.trans_le (p.increasing e))
        (p.strict r _ (by omega) l) h).elim
    exact h
  have d (r : ℕ) (i : j < r) (k₀ : r < k) :
      p.date r + A.M.P.lower ≤ p.date (r+1) :=
    y₀.separated_calls (p.point (by omega : r ≤ p.n)).1
      (p.strict r _ (by omega) (by omega : r+1 ≤ p.n)) (p.point (by omega)).2.1
      (all _ i k₀.le) (all _ (by omega) k₀)
  have e₁ := d (j+1) (by omega) (by omega)
  have e₂ := d (j+2) (by omega) (by omega)
  have late := (p.increasing (by omega : j+3 ≤ k+1)).trans_lt act.short
  simp only [← NNReal.coe_le_coe,← NNReal.coe_lt_coe,NNReal.coe_add,NNReal.coe_mul,
    NNReal.coe_ofNat] at e₁ e₂ late before ratio
  linarith [show (0:ℝ) ≤ (A.M.P.lower:ℝ) from NNReal.coe_nonneg _]

end PairGrid

end
end Gacs.Paper.Seventeen
