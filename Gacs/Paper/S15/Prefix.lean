module

public import Gacs.Paper.S15.LastRow

/-! Use part 4 at earlier dates only in
p.154 step 1.1. For a final row step
to r(t₁) the age argument uses just
the inductive prefix and the actual
endpoint threshold. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {a b : Time} {g : Time → OpenGap} {p q i : Event} {ps : List Event}
    {k L : ℕ}

/-- If the edge has been determined,
a current P₂ with a strict last step
and the successful clock and origin
checks must come from the right. It
cannot start with a new germ. Only
earlier right ages are used here. -/
theorem prior_only (d : Grid A) (c : cleanStep A) (r : ageTable A) (f : germFinish A)
    (h : Chain (forwardOnly A) p ps q) (t : TraceBudget A p ps q)
    (y : 2*k+9*L*p₂ < 2*s.U) (l : 0 < L) (m : q.t ≤ a+L*tau p₂ A.M.P.upper)
    (u : a ≤ p.t) (o : oldEnd A k L q)
    (z : EdgeHistory A g a q.t) (fitting : liveFits A g p ps)
    (w : lastOnly p ps q) (pos : rightOf g q)
    (known : pastAges A a q.t k g) :
    ¬seed A p ∧ rightOf g p := by
  have e : Chain (routeStep A) p ps q := weaken h (fun _ _ b => b.1)
  obtain ⟨n,i⟩ := excludes A d c r f h t y l m u o
  refine ⟨n,(no_cross A d z e u le_rfl ?_).mpr pos⟩
  intro j v b
  have j' := route_date A e v
  rcases j'.2.eq_or_lt with a'|a'
  · have q' := w j v a'
    subst j
    exact pos.not_gt b.2
  obtain ⟨x,y'⟩ := fitting j v
  obtain ⟨germ',z'⟩ := known j ⟨u.trans j'.1,a'⟩ b y' x
  exact i j v germ' z'

/-- For the uncut step-1.1 path, the
fit and last-row tests follow from the
edge origin, final row step and actual
local caller checks. Stopping at a seed
is eliminated, hence the requested
first date and displacement follow. -/
theorem at_start_date {j : Event}
    (d : Grid A) (c : cleanStep A) (r : ageTable A) (f : germFinish A)
    (h : Chain (withinStep A) p ps j) (step : rowStep A j q)
    (final : withinStep A j q)
    (none : Chain (fun i v => ¬underflow A i v) p (ps++[q]) q)
    (t : TraceBudget A p (ps++[q]) q)
    (y : 2*k+9*L*p₂ < 2*s.U) (l : 0 < L) (m : q.t ≤ a+L*tau p₂ A.M.P.upper)
    (u : a ≤ p.t) (o : oldEnd A k L q)
    (z : EdgeHistory A g a q.t) (base : steadyEdge A g a q.t) (b : A.M.B = s.B)
    (v : q.x = (g q.t).r) (known : pastAges A a q.t k g)
    (stop : p.t = a ∨ seed A p) : p.t = a ∧ (g a).r ≤ p.x := by
  have whole := join h (.step final (.nil _))
  have e := weaken h (F := routeStep A) (fun _ _ x => x.1)
  have route := weaken whole (F := routeStep A) (fun _ _ x => x.1)
  have fits := reaches_from_band A d b whole u base v step.2.2.2.1
  obtain ⟨i,k'⟩ := prior_only A d c r f (zip_chain route none) t y l m u o z fits
    (true_last A e step) v.ge known
  have a' := stop.resolve_right i
  exact ⟨a',by unfold rightOf at k'; rwa [a'] at k'⟩

end
end Gacs.Paper.Fifteen
