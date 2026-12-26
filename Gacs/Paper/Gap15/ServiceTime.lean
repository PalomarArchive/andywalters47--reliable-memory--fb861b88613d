module

public import Gacs.Paper.Gap15.Progress
public import Gacs.Paper.S14.Dwell

/-! G → 15.12 and 15.16. Bound the time of one continued service interval by the actual countdown at its beginning. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D}
    {v : Tip s} {a b : Time}

/-- A continued exposed segment preserves any mark. Its delay,
announcement, and kill counters may change on every tick. -/
theorem mark_survives {i j : FrontRead s} (h : ticking i j)
    (m : i.u.center.decaying = true) : j.u.center.decaying = true := by
  have z := (dim_mark _ i.delay h.1).2.1.mpr (Or.inl m)
  exact (congrArg Prod.fst h.2.2.2).symm.trans z

/-- An exposed run still eligible for another revival cannot
have consumed the delay to the first decay mark. -/
theorem unmarked_calls {x : ℕ → FrontRead s} {n : ℕ}
    (e : ∀ k < n, ticking (x k) (x (k+1))) (p : (x n).u.center.decaying = false) :
    (x 0).u.center.decaying = false ∧ n ≤ markDelay := by
  have k := (survived x e).1
  have g := (need_range (x 0)).2
  have d : 2*p₂+1 ≤ need (x n) := by
    rw [need,needed,p,ite_eq_right (by decide : ¬false = true)]
    unfold waitCost
    split <;> omega
  have w : ∀ i ≤ n, (x 0).u.center.decaying = true → (x i).u.center.decaying = true := by
    intro i
    induction i with
    | zero => exact fun _ h => h
    | succ i ih => exact fun h q => mark_survives (e i h) (ih (by omega) q)
  exact ⟨Bool.eq_false_iff.mpr fun f => by rw [w n le_rfl f] at p; contradiction,by omega⟩

/-- A sequence of reads of the boundary site at consecutive
switches. At either end of a weak boundary segment there can be
two upper dwells with a weak sibling. One additional dwell covers
each extreme switch. This is the explicit endpoint obligation. -/
structure Stay (A : Scene s S D) (v : Tip s) (a b : Time) where
  reads : ℕ → FrontRead s
  dates : ℕ → Time
  ticks : ℕ
  top : reads 0 = v.read
  service : ∀ i < ticks, ticking (reads i) (reads (i+1))
  update : ∀ i < ticks, (repairControl (reads i).u (reads i).delay).1 =
    (reads (i+1)).u.center.healing
  site : ℤ
  letter : S → Repair s
  actor : ∀ z, (letter z).toActor = A.F z
  matchesSite : ∀ i ≤ ticks, (reads i).u.center = letter (A.h site (dates i))
  period : A.M.P.upper = s.high
  passed : Fourteen.passed A.M A.h
  regular : rightConstant A.h
  steps : ∀ i < ticks, Seven.nextSwitch A.h site (dates i) (dates (i+1)) ∧
    A.M.L.present (A.h site (dates i)) ∧
    Fourteen.armGuard A.M A.h site (dates (i+1))
  start : dates 0 ≤ a+3*s.high
  finish : b ≤ dates ticks + 3*s.high
  ordered : a ≤ b

namespace Stay
variable (d : Stay A v a b)

/-- The occupied dwell bound is a consequence of the actual
robust direct check at the following switch. -/
theorem paid (i : ℕ) (h : i < d.ticks) : d.dates (i+1) ≤ d.dates i + s.high := by
  obtain ⟨e,l,p⟩ := d.steps i h
  rw [← d.period]
  exact Fourteen.upper d.passed e l p d.regular

/-- Uninterrupted exposure preserves the actual healing number. -/
theorem number (k : ℕ) (v₀ : k ≤ d.ticks) :
    (d.reads k).u.center.healing = v.read.u.center.healing := by
  induction k with
  | zero => rw [d.top]
  | succ k ih =>
    exact (d.update k v₀).symm.trans (((dim_mark _ _ (d.service k v₀).1).1).trans
      (ih (by omega)))

/-- The duration is bounded by the number of uninterrupted
surviving invocations and six endpoint dwells. -/
theorem elapsed : b ≤ a+(d.ticks+6:Time)*s.high := by
  have f : ∀ i ≤ d.ticks, d.dates i ≤ a + (i+3:Time)*s.high := by
    intro i
    induction i with
    | zero => exact fun _ => by simpa using d.start
    | succ i ih =>
      intro h
      refine (d.paid i h).trans ((add_le_add_left (ih (by omega)) _).trans_eq ?_)
      push_cast
      ring
  exact d.finish.trans ((add_le_add_left (f _ le_rfl) _).trans_eq (by ring))

include d in
/-- An unbroken exposure can pay no more than one marking
delay and the two phases of the death timer. -/
theorem retreat : b ≤ a+(retreatCost v:Time)*s.high := by
  have h := (survived d.reads d.service).2
  rw [d.top] at h
  have k : d.ticks+6 ≤ retreatCost v := by
    unfold retreatCost flag
    split
    · rename_i z
      have e := Fourteen.range v.read.death (by decide)
      rw [need,needed,ite_eq_left z] at h
      unfold returnCost
      omega
    · have p := (need_range v.read).2
      unfold outCost returnCost
      omega
  exact d.elapsed.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast k) zero_le) _)

/-- A successful new revival reaches its read while the donor
is unmarked, so the outward move costs just one delay. -/
theorem outward (p : (d.reads d.ticks).u.center.decaying = false) :
    flag v = false ∧ b ≤ a+(outCost:Time)*s.high := by
  have l := unmarked_calls d.service p
  rw [d.top] at l
  have q : d.ticks+6 ≤ outCost := by unfold outCost; omega
  exact ⟨l.1,d.elapsed.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast q) zero_le) _)⟩

end Stay

end
end Gacs.Paper.Gap15
