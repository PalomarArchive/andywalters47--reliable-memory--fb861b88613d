module

public import Gacs.Paper.Gap15.Advance
public import Gacs.Paper.S15.Before
public import Gacs.Paper.S15.PhysicalAge
public import Gacs.Paper.S14.Safe

/-! G → 15.16 and 15.12(4). Use last deaths and §10.16 to reconstruct the actual predecessors of swept points. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D}

def mesh (s : Level) (G : OpenGap) (x : ℤ) := inside G x ∧ (s.B:ℤ) ∣ G.r-x

/-- A sweep supplies an actual dead switch at each swept body.
The dates can be different. All later switches are tested
against the underlying transition table on that column. -/
structure Sweep (A : Scene s S D) (G : OpenGap) (a b : Time) where
  ground : Ground A
  width : A.M.B = s.B
  low : A.M.P.lower = s.low
  date : ℤ → Time
  stamp : ∀ x, mesh s G x → a ≤ date x ∧ date x ≤ b ∧ switch A.h x (date x) ∧
    ¬(atCell A ⟨x,date x⟩).kind.live
  clean : ∀ x, mesh s G x → ∀ t ∈ Set.Ioc (date x) b, switch A.h x t →
    tested A ⟨x,t⟩ ∧ Fourteen.guard A.M A.h x t true

def producedAt (A : Scene s S D) (x : ℤ) (u t : Time) :=
  Ten.produced A.M.L A.M.Tr (Ten.neighborhood A.M.L A.M.B (atTime A.h u) x) (A.h x t)

/-- The read is taken during the last, uninterrupted input
dwell of the site that is being activated. -/
def holdsUntil (A : Scene s S D) (x : ℤ) (u t : Time) :=
  ∀ i ∈ Set.Ico u t, A.h x i = A.h x u

namespace Sweep
variable {G : OpenGap} {a b t : Time} {x : ℤ} (w : Sweep A G a b)

/-- A genuinely live point after a dead switch was produced by
a local read strictly later than that death. The read precedes
the observed state by at least a quarter of a lower period. -/
theorem read_exact (m : mesh s G x) (l : w.date x ≤ t) (r : t ≤ b)
    (h : (atCell A ⟨x,t⟩).kind.live) :
    ∃ u z, w.date x < u ∧ u+s.low/4 ≤ z ∧ z ≤ t ∧
      switch A.h x z ∧ A.h x t = A.h x z ∧ z < u+A.M.P.upper ∧ holdsUntil A x u z ∧ producedAt A x u z := by
  obtain ⟨_,_,dx,dead⟩ := w.stamp x m
  have f := w.ground.regular.finite
  have v := w.ground.regular.right
  obtain ⟨z,o,q,e,last⟩ := latest v f x t
  have k : w.date x < z := by
    refine lt_of_le_of_ne (last _ l dx) ?_
    intro g
    apply dead
    simp only [atCell,g,←e]
    exact h
  have p := zero_le.trans_lt k
  obtain ⟨i,y,u,g⟩ := prior f p q
  obtain ⟨test,guard⟩ := w.clean x m z ⟨k,o.trans r⟩ q
  have live : (atCell A ⟨x,z⟩).kind.live := by
    unfold atCell; simp only [←e]; exact h
  have old : A.M.L.present (A.h x i) := by
    rcases prior_live A w.ground test live with ⟨j,_⟩|⟨c,d,h₀⟩
    · exact False.elim (p.ne' j)
    have t' : leftValue A.h x z (A.h x i) := ⟨i,u.1,fun _ l₀ u₀ => throughout v u l₀.le u₀⟩
    rwa [left_unique t' d]
  obtain ⟨j,d,lag,upper',_,got⟩ := observation w.ground.tests v f y u old guard
  rw [w.low] at lag
  refine ⟨j,z,(g _ k dx).trans_lt d,lag,o,q,e,upper',?_,got⟩
  intro y hy
  exact (throughout v u (d.le.trans hy.1) hy.2).trans
    (throughout v u d.le (hy.1.trans_lt hy.2)).symm

/-- Dropping the intervening switch date preserves the producing
input and the lower bound on elapsed time. -/
theorem read (m : mesh s G x) (l : w.date x ≤ t) (r : t ≤ b)
    (h : (atCell A ⟨x,t⟩).kind.live) :
    ∃ u, w.date x < u ∧ u+s.low/4 ≤ t ∧ producedAt A x u t := by
  obtain ⟨u,_,g,e,f,_,v,_,_,i⟩ := w.read_exact m l r h
  exact ⟨u,g,e.trans f,by unfold producedAt; rw [v]; exact i⟩

end Sweep

end
end Gacs.Paper.Gap15
