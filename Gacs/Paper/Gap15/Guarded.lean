module

public import Gacs.Paper.Gap15.Observed
public import Gacs.Paper.Gap15.Moves

/-! G → 15.12. Observe a supporting parent through any number of unmarked repeat visits. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D}

namespace Fields

/-- Surviving active centers execute 14.22. The hypothesis
specifies only this local write, even off the exposed boundary. -/
def controls (p : Fields A) :=
  ∀ i z, Ten.produced A.M.L A.M.Tr i z → (p.repair i.center).kind.live →
    (p.repair z).kind.live →
    repairControl (p.input i) (p.delay i.center) =
      ((p.repair z).healing,(p.repair z).decaying,p.delay z)

/-- 14.22 on the two active branches. The sustained-edge
account uses only these local inputs. In particular it does
not require a value for the unexposed reset delay. -/
def activeWrites (p : Fields A) :=
  ∀ i z, Ten.produced A.M.L A.M.Tr i z → physical (A := A) i → (p.repair i.center).kind.live →
    (p.repair z).kind.live →
    (anyExposed (p.input i) ∨ Fourteen.higher (p.input i)) →
    repairControl (p.input i) (p.delay i.center) =
      ((p.repair z).healing,(p.repair z).decaying,p.delay z)

/-- The printed control rule gives these two projections. -/
theorem controls.active {p : Fields A} (z : p.controls) : p.activeWrites :=
  fun _ _ f _ x y _ => z _ _ f x y

/-- During an excursion a parent can still be exposed on its
other side. No flag or timing conclusion is requested of it.
The visible alternative can use either of its neighbors. -/
structure Watch (p : Fields A) (x : ℤ) (a b : Time) : Prop where
  regular : rightConstant A.h
  finite : finiteSwitches A.h
  high : A.M.P.upper = s.high
  test : passed A.M A.h
  law : p.writes
  saved : p.activeWrites
  bright : ∀ t ∈ Set.Icc a b, A.M.L.present (A.h x t) ∧ (p.repair (A.h x t)).kind.live
  guard : ∀ t ∈ Set.Icc a b, Fourteen.guard A.M A.h x t true
  support : ∀ t ∈ Set.Ioo a b, anyExposed (p.input (nearby (A := A) x t)) ∨
    Fourteen.higher (p.input (nearby (A := A) x t))

variable {a b c d : Time} {x : ℤ} {p : Fields A}

/-- All exposed intervals also admit the more general accounting
provided the rule satisfies the full control assignment. -/
theorem Open.watched (g : p.Open x a b) (z : p.controls) : p.Watch x a b :=
  ⟨g.regular,g.finite,g.high,g.test,g.law,z.active,g.bright,g.guard,fun t h => Or.inl (g.edge t h)⟩

end Fields

/-- A physical sequence of local updates, with every read
guarded by exposure or by an observation of greater Healing. -/
structure Sequence (p : Fields A) (x : ℤ) (a b : Time) extends Span A.h x a b where
  read : ℕ → FrontRead s
  state : ∀ i, corresponds p (read i) x (t i)
  atTimeRead : ∀ i < n, ∃ v ∈ Set.Ioo (t i) (t (i+1)),
    (read i).u = p.input (Fields.nearby (A := A) x v)
  next : ∀ i < n, nextControl (read i) (read (i+1))
  live : ∀ i < n, anyExposed (read i).u ∨ Fourteen.higher (read i).u
  kill : ∀ i < n, anyExposed (read i).u → (read i).u.center.kind = .member →
    (decay (read i).u (read i).death).2 =
    some (read (i+1)).death

variable {a b : Time} {x : ℤ} {p : Fields A}

/-- Extract the simultaneous writes from the §10.16 checks.
In particular the timers used here cannot be arranged after
the fact to make an unmarked return inexpensive. -/
theorem Fields.Watch.sample (g : p.Watch x a b) (h : a ≤ b)
    (i : switch A.h x a) (j : switch A.h x b) : Nonempty (Sequence p x a b) := by
  obtain ⟨w⟩ := enumerate g.finite i j h
  have localInput (m : ℕ) : ∃ r : Ten.Input S, r.center = A.h x (w.t m) ∧
      (m < w.n → (anyExposed (p.input r) ∨ Fourteen.higher (p.input r)) ∧
        Ten.produced A.M.L A.M.Tr r (A.h x (w.t (m+1))) ∧
        ∃ v ∈ Set.Ioo (w.t m) (w.t (m+1)), r = Fields.nearby (A := A) x v) := by
    by_cases k : m < w.n
    · have l := w.member m k.le
      have u := w.member (m+1) k
      obtain ⟨t,v,q,_,same,y⟩ := observation g.test g.regular g.finite (w.seen m k.le)
        (w.consecutive m k) (g.bright _ l).1 (g.guard _ u)
      have z : 0 < A.M.P.lower/4 := div_pos A.M.P.pos (by norm_num)
      have e := (lt_add_of_pos_right t z).trans_le q
      exact ⟨Fields.nearby (A := A) x t,same,fun _ =>
        ⟨g.support t ⟨l.1.trans_lt v,e.trans_le u.2⟩,y,t,⟨v,e⟩,rfl⟩⟩
    exact ⟨Fields.nearby (A := A) x (w.t m),rfl,fun l => False.elim (k l)⟩
  choose r f y using localInput
  have atSite (m : ℕ) : corresponds p (p.read (r m)) x (w.t m) := by
    simp [corresponds,Fields.read,Fields.input,f]
  have real (m : ℕ) (k : m < w.n) : Fields.physical (A := A) (r m) := by
    obtain ⟨v,_,b⟩ := (y m k).2.2
    exact ⟨atTime A.h v,x,b⟩
  refine ⟨⟨w,fun m => p.read (r m),atSite,?_,?_,fun m k => (y m k).1,?_⟩⟩
  · intro m k
    obtain ⟨v,a,b⟩ := (y m k).2.2
    exact ⟨v,a,by rw [b]; rfl⟩
  · intro m k
    unfold nextControl
    rw [(atSite (m+1)).1,(atSite (m+1)).2.1]
    exact g.saved _ _ (y m k).2.1 (real m k) (by rw [f]; exact (g.bright _ (w.member m k.le)).2)
      (g.bright _ (w.member _ k)).2 (y m k).1
  · intro m k o
    rw [(atSite (m+1)).2.2]
    exact (g.law _ _ (y m k).2.1 (real m k) (by rw [f]; exact (g.bright _ (w.member m k.le)).2)
      (g.bright _ (w.member _ k)).2 o).2

end
end Gacs.Paper.Gap15
