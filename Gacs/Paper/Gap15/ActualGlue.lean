module

public import Gacs.Paper.Gap15.WarmGlue
public import Gacs.Paper.S17.ClockConnection

/-! G → 15.17. Actual simultaneous and staggered control calls on a sustained member pair. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d) {x y : ℤ} {r : Bool} {a b u v t : Time} {i k : ℕ}

/-- Even a call pending before the initial observation moves
the clock by at most one unit around its actual cycle. -/
theorem unit_on {w : Ten.Input (Control.S j.s)} {z : Control.D j.s}
    (h : Control.Follows w z) (l : w.center.2.kind = .member) (m : z.kind = .member) :
    |offset w.center.2.repair.age z.repair.age| ≤ 1 := by
  change |offset (Control.cells w).center.age z.repair.age| ≤ 1
  have live : z.kind.live := by rw [m]; trivial
  have age := congrArg Head.age (h.head live.1)
  rcases (h.survivor (by rw [l]; trivial) live).2 with ⟨_,e⟩|⟨f,_,e⟩
  · rw [e] at age
    change z.repair.age = Control.ageOut w at age
    rw [age,Control.ageOut]
    split
    · rw [Control.rephase]
      split
      · split
        · rw [adjusted]
          cases w.center.2.raise <;> decide
        rw [(offset_zero _ _).mpr rfl]
        decide
      rw [(offset_zero _ _).mpr rfl]
      decide
    rw [Control.movement,Control.marchStep_eq]
    have q := (march_amount (Control.cells w) w.center.2.marchWait).2
    exact abs_le.mpr ⟨le_trans (by decide : (-1:ℤ) ≤ 0) q.1,q.2⟩
  rw [e] at age
  rw [(cut_offset f.1 (congrArg Fin.val age)).1]
  decide

/-- Read the actual switches at both physical sites. An old
pending operation is allowed to see a different neighbor before
the opening date. There is no hypothesis about that read. -/
theorem warm_grid (g : PairGrid j.A.h x y a b) (pos : Gap15.near j.A x r = y)
    (fund : Gap15.funded j.s) (left : MemberRun j.A x a b)
    (right : MemberRun j.A y a b) (matchAll : ∀ k ≤ g.n,
      Matched (j.markAt x (g.date k)).toCell (j.markAt y (g.date k)).toCell r) :
    Warm (fun w => j.markAt x (g.date w)) (fun w => j.markAt y (g.date w))
      r g.date j.A.M.P.upper g.n := by
  refine ⟨matchAll,?_,?_,?_⟩
  · intro k h
    have z := g.point (i:=k+1) h
    have w := g.point h.le
    exact (j.stored fund left z.1 z.2.1).trans (j.stored fund left w.1 w.2.1).symm
  · intro i h
    by_cases c : j.A.h x (g.date (i+1)) = j.A.h x (g.date i)
    · simp only [markAt,c,(offset_zero _ _).mpr rfl]
      decide
    obtain ⟨v,e,eq⟩ := PairGrid.active (A:=j.A) g left h c
    have z := g.point (i:=i+1) h
    have w := g.point h.le
    have m : member j.A x v := by
      unfold member
      rw [eq]
      exact left.live _ ⟨w.1,w.2.1⟩
    have b₀ := j.physical (atTime j.A.h v) x _ e.called
    have b₁ := left.live _ ⟨z.1,z.2.1⟩
    change (j.cell (j.A.h x v)).2.kind = .member at m
    change (j.cell (j.A.h x (g.date (i+1)))).2.kind = .member at b₁
    have y := j.unit_on b₀ m b₁
    change |offset (j.markAt x v).age (j.markAt x (g.date (i+1))).age| ≤ 1 at y
    unfold markAt at y
    rw [eq] at y
    exact y
  intro k kn late change
  rw [g.first] at late
  exact j.checked_one g pos left right j.retained (by
    have h := (matchAll 0 (Nat.zero_le _)).fit
    rw [g.first] at h
    exact h) kn (Or.inr late) change

/-- Specialize to an initial link. -/
theorem warm_at (g : PairGrid j.A.h x y a b) (pos : Gap15.near j.A x r = y)
    (fund : Gap15.funded j.s) (left : MemberRun j.A x a b)
    (right : MemberRun j.A y a b) (contact : siblings (j.occupant x a) (j.occupant y a) r) :
    Warm (fun w => j.markAt x (g.date w)) (fun w => j.markAt y (g.date w))
      r g.date j.A.M.P.upper g.n :=
  j.warm_grid g pos fund left right
    (fun _ h => j.matches_at g fund left right j.retained j.retained contact h)

/-- If the members stayed siblings for the preceding two
upper dwells, clock disagreement alone cannot split them at
the final instant. This includes a simultaneous Finish. -/
theorem glue_at (fund : Gap15.funded j.s)
    (left : MemberRun j.A x a t) (right : MemberRun j.A (Gap15.near j.A x r) a t)
    (span : a+2*j.A.M.P.upper ≤ t)
    (old : ∀ v ∈ Set.Ico a t, siblings (j.occupant x v)
      (j.occupant (Gap15.near j.A x r) v) r) :
    siblings (j.occupant x t) (j.occupant (Gap15.near j.A x r) t) r := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x (Gap15.near j.A x r) left.first
  have pos := j.A.M.P.pos.trans_le j.A.M.P.ordered
  have start := old a ⟨le_rfl,(lt_add_of_pos_right _ (by positivity : 0 < 2*j.A.M.P.upper)).trans_le span⟩
  have f := j.warm_at g rfl fund left right start
  have h := j.warm_at g.swap (r:=!r) (Gap15.back_site _ _ _) fund right left (swap _ _ r start)
  have e := f.glue h g.increasing (by rw [g.first,g.last]; exact span)
    (by rw [g.first]; exact start) (fun i l => old _ ⟨(g.point l.le).1,
      (g.strict i g.n l le_rfl).trans_eq g.last⟩)
  rwa [g.last] at e

end Stage
end
end Gacs.Paper.Frontier
