module

public import Gacs.Paper.Gap15.Wing
public import Gacs.Paper.Gap15.Exclude

/-! G → 15.16. Supply the common left-limit history for two-sided noncrossing from the weak side of the primary path. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n m i : ℕ}

namespace Boundary
variable {b : Boundary p n}

/-- D15.15 on the left face, keeping weak sibling intervals
distinct from the simultaneous strong link at the very end.
The first time of the final visit can equal the target date. -/
structure Face (b : Boundary p n) : Prop where
  strict : ∀ i < n, b.time i < b.time (i+1)
  alive : ∀ i ≤ n, ∀ t ∈ Set.Ico (b.time i) (b.time (i+1)),
    (atCell A ⟨b.site i,t⟩).kind.live
  last : (atCell A ⟨b.site n,b.endTime⟩).kind.live
  weak : ∀ i ≤ n, ∀ t ∈ Set.Ioo (b.time i) (b.time (i+1)), ¬strongLeft A (b.site i) t
  finalEdge : ¬joined A (b.site n) b.endTime
  deaths : b.singleDeaths

namespace Face
variable (h : b.Face)
include h

/-- A strong left link at a retreating cell's left limit
would have occupied a nonempty part of its weak interval. -/
theorem unpaired (g : i < n) : ¬leftBefore A (b.site i) (b.time (i+1)) := by
  rintro ⟨a,e,k⟩
  obtain ⟨u,y,z⟩ := exists_between (max_lt e (h.strict _ g))
  exact h.weak i g.le u ⟨(le_max_right _ _).trans_lt y,z⟩
    (k u ⟨(le_max_left _ _).trans_lt y,z⟩)

/-- The weak edge condition includes the creation test used
in the one-sided argument, including the final exposed instant. -/
theorem noChild (g : i ≤ n) {t : Time}
    (l : b.time i < t) (u : t < b.time (i+1) ∨ (i = n ∧ t ≤ b.time (n+1))) :
    ¬newLeft A (b.site i) t := by
  rintro ⟨x,v,p₀,sw,read,sib⟩
  obtain ⟨z,old,k,f,q⟩ := read
  have sx : b.site i - A.M.B = x := by
    change b.site i = x+(A.M.B:ℤ) at z
    omega
  have s' : joined A (b.site i) t := by unfold joined; rwa [sx]
  have life : strongLeft A (b.site i) t := by
    refine ⟨t,le_rfl,fun i e => le_antisymm e.2 e.1 ▸ s',Or.inr (Or.inl ?_)⟩
    rw [sx]
    refine ⟨sw,v,p₀,old,f,?_⟩
    change (atCell A ⟨x,t⟩).kind ≠ .germ at k
    unfold issuer
    rw [ite_eq_right k]
    exact q
  rcases u with a|⟨eq,a⟩
  · exact h.weak i g t ⟨l,a⟩ life
  subst i
  rcases a.eq_or_lt with v|v
  · subst t
    exact h.finalEdge s'
  exact h.weak _ g t ⟨l,v⟩ life

/-- Every physical right-component path has the ordered
event record used by the two-sided noncrossing lemma. -/
def track (h : b.Face) : EdgeTrace (band A b.origin) true b.endTime n where
  toRoute := b.toRoute
  t := b.time
  strict := h.strict
  limit := fun _ l => b.time_mono le_rfl (Nat.le_succ_of_le l)
  active := by
    intro j l t e g k
    rcases l.eq_or_lt with x|x
    · subst j
      rcases g.eq_or_lt with c|c
      · subst t
        exact h.last
      exact h.alive _ le_rfl _ ⟨e,c⟩
    exact h.alive j l t ⟨e,k x⟩
  death := by
    intro j l a
    obtain ⟨u,_,dead⟩ := h.deaths j l a
    exact ⟨u,dead,iff_of_false (h.unpaired l) (by decide)⟩

end Face
end Boundary

end
end Gacs.Paper.Gap15
