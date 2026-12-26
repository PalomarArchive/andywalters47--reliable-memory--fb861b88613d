module

public import Gacs.Paper.Lift21.Prefixes
public import Gacs.Paper.Lift21.Charges

/-! C ← 21.11. Extend a predictable partial family to every physical path. In particular a late fault cannot erase a previously charged choice. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

abbrev anchorTime (r : Request) : Time := r.2.2
abbrev Slot (N : ℕ) := Fin N × Fin 4
def exposure (f : Layout) (n : ℕ) (r : Request) :=
  Seven.region (future f n r.2.1 (anchorTime r))

/-- A partial schedule describes only the contests where a price
will be used. It may refer to an arbitrary set H, but each actual
choice must already be fixed on H by its own raw prefix. -/
structure Schedule (b : Bottom) (n : ℕ) (V : Seven.Region) (N : ℕ)
    (H : Set (Sample b)) where
  sites : Finset ℤ
  limit : Time
  nonzero : 1 ≤ limit
  ask : Sample b → Slot N → Option Request
  window : ∀ w ∈ H, ∀ i r, ask w i = some r →
    1 ≤ anchorTime r ∧ anchorTime r + 3*upper b.plan.R n ≤ limit
  inside : ∀ w ∈ H, ∀ i r, ask w i = some r → exposure b.plan n r ⊆ V
  localChoice : ∀ w ∈ H, ∀ i r, ask w i = some r → ∀ v ∈ H,
    agrees sites (anchorTime r) w v → ask v i = some r
  apart : ∀ w ∈ H, ∀ i j, i.1 ≠ j.1 → ∀ r s, ask w i = some r → ask w j = some s →
    Disjoint (exposure b.plan n r) (exposure b.plan n s)
  narrow : ∀ w ∈ H, ∀ i j, i ≠ j → ∀ r s, ask w i = some r → ask w j = some s →
    Disjoint (atSite b.plan n r.2.1 r.2.2) (atSite b.plan n s.2.1 s.2.2)

namespace Schedule
variable {b : Bottom} {n N : ℕ} {V : Seven.Region} {H : Set (Sample b)}
    (p : Schedule b n V N H) (i : Slot N)

def eligible (w : Sample b) (r : Request) :=
  ∃ v ∈ H, p.ask v i = some r ∧ agrees p.sites (anchorTime r) v w

def issued (w : Sample b) : Option Request :=
  if h : ∃ r, p.eligible i w r then some h.choose else none

variable {p i} {j : Slot N} {w v : Sample b} {r s : Request}

/-- If two windows have admissible continuations on the same path,
the later continuation already contains the earlier choice. -/
theorem coexist (a : p.eligible i w r) (d : p.eligible j w s)
    (l : anchorTime r ≤ anchorTime s) :
    ∃ z ∈ H, p.ask z i = some r ∧ p.ask z j = some s := by
  obtain ⟨x,h,e,q⟩ := a
  obtain ⟨y,k,g,t⟩ := d
  exact ⟨y,k,p.localChoice x h i r e y k (q.join ((t.cut l).flip)),g⟩

/-- There can be only one choice for a slot on a given path. -/
theorem unique (a : p.eligible i w r) (d : p.eligible i w s) : r = s := by
  rcases le_total (anchorTime r) (anchorTime s) with k|k
  · obtain ⟨_,_,u,e⟩ := coexist a d k
    exact Option.some.inj (u.symm.trans e)
  · obtain ⟨_,_,u,e⟩ := coexist d a k
    exact Option.some.inj (e.symm.trans u)

/-- Every eligible choice is issued, and no other choice is issued. -/
theorem issued_iff : p.issued i w = some r ↔ p.eligible i w r := by
  unfold issued
  split
  · rename_i h
    exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,fun d =>
      congrArg some (unique h.choose_spec d)⟩
  · rename_i h
    exact ⟨by simp,fun e => False.elim (h ⟨r,e⟩)⟩

/-- Issuing a request depends only on available observations at its anchor. -/
theorem fixed (e : p.issued i w = some r)
    (h : agrees p.sites (anchorTime r) w v) : p.issued i v = some r := by
  obtain ⟨z,k,t,g⟩ := issued_iff.mp e
  exact issued_iff.mpr ⟨z,k,t,g.join h⟩

/-- The original decisions, including skipped slots, are preserved. -/
theorem preserved (p : Schedule b n V N H) (i : Slot N) (g : w ∈ H) :
    p.issued i w = p.ask w i := by
  cases e : p.issued i w with
  | some r =>
    obtain ⟨z,k,t,h⟩ := issued_iff.mp e
    exact (p.localChoice z k i r t w g h).symm
  | none =>
    cases a : p.ask w i with
    | none => rfl
    | some r => exact e.symm.trans (issued_iff.mpr ⟨w,g,a,fun _ _ _ _ => rfl⟩)

/-- A dirty continuation can combine two decisions only if one
clean path also contains both. Thus disjointness survives extension. -/
theorem separate (ne : i.1 ≠ j.1) (a : p.issued i w = some r)
    (d : p.issued j w = some s) :
    Disjoint (exposure b.plan n r) (exposure b.plan n s) := by
  rcases le_total (anchorTime r) (anchorTime s) with k|k
  · obtain ⟨z,g,u,e⟩ := coexist (issued_iff.mp a) (issued_iff.mp d) k
    exact p.apart z g i j ne r s u e
  · obtain ⟨z,g,u,e⟩ := coexist (issued_iff.mp d) (issued_iff.mp a) k
    exact p.apart z g i j ne r s e u

/-- The same continuation argument separates the primary observations. -/
theorem independent (ne : i ≠ j) (a : p.issued i w = some r)
    (d : p.issued j w = some s) :
    Disjoint (atSite b.plan n r.2.1 r.2.2) (atSite b.plan n s.2.1 s.2.2) := by
  rcases le_total (anchorTime r) (anchorTime s) with k|k
  · obtain ⟨z,g,u,e⟩ := coexist (issued_iff.mp a) (issued_iff.mp d) k
    exact p.narrow z g i j ne r s u e
  · obtain ⟨z,g,u,e⟩ := coexist (issued_iff.mp d) (issued_iff.mp a) k
    exact p.narrow z g i j ne r s e u

/-- A real request respects the deterministic interval and the entire
spatial strip, even on paths outside the original domain. -/
theorem bounds (a : p.issued i w = some r) :
    (1 ≤ anchorTime r ∧ anchorTime r+3*upper b.plan.R n ≤ p.limit) ∧
      exposure b.plan n r ⊆ V := by
  obtain ⟨z,g,h,_⟩ := issued_iff.mp a
  exact ⟨p.window z g i r h,p.inside z g i r h⟩

end Schedule

end
end Gacs.Paper.Lift21
