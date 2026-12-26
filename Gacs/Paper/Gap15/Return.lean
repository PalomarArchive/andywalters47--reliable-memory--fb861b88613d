module

public import Gacs.Paper.Gap15.ServiceTime

/-! G → 15.12 repeated service. Recover the returning parent's flag from Control-decay, preserving the possibility of further arms behind that parent. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level}

/-- The three decay-control fields of the next local letter.
This allows arbitrary March, healing clock and other writes
that preserve the three named components. -/
def nextControl (a b : FrontRead s) :=
  repairControl a.u a.delay = (b.u.center.healing,b.u.center.decaying,b.delay)

/-- At an exposed parent or one still seeing the larger child,
Control-decay cannot clear either the number or a set flag. A larger
child that is not dying sets the flag at once. -/
theorem carried {a b : FrontRead s} (e : nextControl a b)
    (h : anyExposed a.u ∨ Fourteen.higher a.u) :
    b.u.center.healing = a.u.center.healing ∧
    (a.u.center.decaying = true ∨ ¬slowMark a.u a.delay → b.u.center.decaying = true) := by
  unfold nextControl at e
  by_cases p : slowMark a.u a.delay
  · obtain ⟨t,v,_⟩ := dim_mark a.u a.delay p
    rw [e] at t v
    exact ⟨t,fun r => v.mpr (Or.inl (r.resolve_right (not_not.mpr p)))⟩
  · have q : ¬anyExposed a.u := fun k => p (.inl k)
    rw [fast_mark a.u a.delay q (by_contra fun k => p (.inr ⟨h.resolve_left q,k⟩))] at e
    exact ⟨(congrArg Prod.fst e).symm,fun _ => (congrArg (fun z => z.2.1) e).symm⟩

/-- A supporting parent while its child and further descendants
advance, pause or are successively removed. A short end exposed
on both sides may use its slow timeout instead. The protected
sibling case needs one nonexposed observation of the larger child
before that child announces its death. -/
structure Behind (a b : FrontRead s) where
  run : ℕ → FrontRead s
  n : ℕ
  first : run 0 = a
  last : run n = b
  writes : ∀ i < n, nextControl (run i) (run (i+1))
  visible : ∀ i < n, anyExposed (run i).u ∨
    ∃ j, ¬Fourteen.endPort (run i).u.center j ∧
      a.u.center.healing.val < ((run i).u.side j).healing.val
  notices : ∃ i < n, ¬slowMark (run i).u (run i).delay ∨ due (run i).u (run i).delay ∨
    (run i).u.center.decaying = true

/-- A parent that saw the higher neighbor on such a call
is marked on its return. No reset at any other zero-valued site
is excluded. In particular this applies again to a fresh arm. -/
theorem Behind.mark {a b : FrontRead s} (h : Behind a b) :
    b.u.center.healing = a.u.center.healing ∧ b.u.center.decaying = true := by
  obtain ⟨k,v,r⟩ := h.notices
  have f : ∀ m ≤ h.n, (h.run m).u.center.healing = a.u.center.healing ∧
      (k < m → (h.run m).u.center.decaying = true) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨by rw [h.first],fun g => False.elim (Nat.not_lt_zero _ g)⟩
    | succ m ih =>
      intro b₀
      obtain ⟨e,t⟩ := ih (by omega)
      have l := h.visible m b₀
      have g : anyExposed (h.run m).u ∨ Fourteen.higher (h.run m).u := by
        unfold Fourteen.higher
        rw [e]
        exact l
      obtain ⟨j,u⟩ := carried (h.writes _ b₀) g
      refine ⟨j.trans e,?_⟩
      intro o
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ o) with z|z
      · exact u (Or.inl (t z))
      subst m
      rcases r with p|p|p
      · exact u (Or.inr p)
      · by_cases q : slowMark (h.run k).u (h.run k).delay
        · have d := (dim_mark _ (h.run k).delay q).2.1
          have w := h.writes _ b₀
          unfold nextControl at w
          rw [w] at d
          exact d.mpr (Or.inr p)
        · exact u (Or.inr q)
      · exact u (Or.inl p)
  obtain ⟨q,j⟩ := f h.n le_rfl
  rw [h.last] at q j
  exact ⟨q,j v⟩

end
end Gacs.Paper.Gap15
