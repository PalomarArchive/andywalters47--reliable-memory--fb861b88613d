module

public import Gacs.Paper.S02.Fields
public import Gacs.Strong.Partition

/-! Gács, math/0003117v2, §2.3, pp. 15–16, Definitions
2.9–2.12. A filtration may contain additional information.
For the reviewed discrete law, rows through the current
integer date are included. Half-open interval tests whose two
endpoints lie in the past are measurable in this filtration. -/

@[expose] public section

namespace Gacs.Paper
open MeasureTheory
open Gacs.Strong (Path Word Past)
noncomputable section

variable {Ω X S : Type} {q : ℕ}

def constantOn (h : Ω → History X S) (x : X) (a b : Time) (s : S) :=
  {ω | ∀ t : Time, a ≤ t → t < b → h ω x t = s}

@[instance_reducible] def events (h : Ω → History X S) (W : Set (X × Time)) :=
  MeasurableSpace.generateFrom
    {B | ∃ x a b s, (x,a) ∈ W ∧ (x,b) ∈ W ∧ B = constantOn h x a b s}

def elapsed (X : Type) (t : Time) := {z : X × Time | z.2 ≤ t}

/-- Enlarging a region of space-time only increases the
information supplied by its interval tests. -/
theorem events_mono (h : Ω → History X S) {U V : Set (X × Time)} (e : U ⊆ V) :
    events h U ≤ events h V := by
  apply MeasurableSpace.generateFrom_mono
  rintro B ⟨x,a,b,s,l,r,w⟩
  exact ⟨x,a,b,s,e l,e r,w⟩

/-- Example 2.13. The observable sigma-fields through a date
are increasing, independently of any enlargement. -/
theorem events_increase (h : Ω → History X S) : Monotone (fun t => events h (elapsed X t)) :=
  fun _ _ le => events_mono h fun _ v => le_trans v le

structure RandomHistory (Ω X S : Type) [MeasurableSpace Ω] [MeasurableSpace S] where
  law : Measure Ω
  prob : IsProbabilityMeasure law
  path : Ω → History X S
  measurable : Measurable path

structure Filtration [MeasurableSpace Ω] (h : Ω → History X S) where
  know : Time → MeasurableSpace Ω
  increasing : Monotone know
  inside : ∀ t, know t ≤ ‹MeasurableSpace Ω›
  observed : ∀ t, events h (elapsed X t) ≤ know t

/-- The literal union of earlier event families in Definition
2.12. No closure as a sigma-field is asserted for this union. -/
def before [MeasurableSpace Ω] {h : Ω → History X S} (A : Filtration h)
    (t : Time) (E : Set Ω) := ∃ u < t, MeasurableSet[A.know u] E

@[instance_reducible] def pastSpace (X : Type) (q n : ℕ) : MeasurableSpace (Path X q) where
  MeasurableSet' := Past n
  measurableSet_empty := ⟨MeasurableSet.empty,fun _ _ _ e => e⟩
  measurableSet_compl := by
    intro _ h
    exact ⟨h.1.compl,fun u v e no yes => no (h.2 v u (fun m hm => (e m hm).symm) yes)⟩
  measurableSet_iUnion := by
    intro B h
    refine ⟨MeasurableSet.iUnion fun k => (h k).1,?_⟩
    intro u v e present
    obtain ⟨k,bk⟩ := Set.mem_iUnion.mp present
    exact Set.mem_iUnion.mpr ⟨k,(h k).2 u v e bk⟩

/-- A test fixing one state throughout a half-open real
interval ending by t is known from the integer rows through t. -/
theorem known_interval (x : X) (a b t : Time) (s : Word q) (le : b ≤ t) :
    Past ⌊t⌋₊ (constantOn (hold (X := X) (S := Word q)) x a b s) := by
  let active (n : ℕ) := ∃ u : Time, a ≤ u ∧ u < b ∧ ⌊u⌋₊ = n
  have eq : constantOn (hold (X := X) (S := Word q)) x a b s =
      ⋂ n : ℕ, {w : Path X q | active n → w n x = s} := by
    ext w
    constructor
    · intro h
      apply Set.mem_iInter.mpr
      rintro _ ⟨u,l,r,rfl⟩
      exact h u l r
    · exact fun h u l r => Set.mem_iInter.mp h _ ⟨u,l,r,rfl⟩
  constructor
  · rw [eq]
    apply MeasurableSet.iInter
    intro n
    by_cases v : active n
    · simp only [v,true_implies]
      exact measurableSet_eq_fun (Strong.read_point n x) measurable_const
    · simp [v]
  · intro w u e h r l z
    unfold hold
    rw [← e _ (Nat.floor_mono (z.le.trans le))]
    exact h r l z

/-- The reviewed past-event predicate supplies a genuine
filtration of a discrete history, including all of Definition
2.11's interval events and the state at the current date. -/
def natural (X : Type) (q : ℕ) : Filtration (hold (X := X) (S := Word q)) where
  know t := pastSpace X q ⌊t⌋₊
  increasing _ _ le _ h :=
    ⟨h.1,fun w u e hw => h.2 w u (fun k hk => e k (hk.trans (Nat.floor_mono le))) hw⟩
  inside _ _ h := h.1
  observed := by
    intro t
    apply MeasurableSpace.generateFrom_le
    rintro B ⟨x,a,b,s,_,r,rfl⟩
    exact known_interval x a b t s r

/-- An integer-date past event is measurable exactly in the
corresponding member of this filtration. -/
theorem past_iff (n : ℕ) (E : Set (Path X q)) :
    MeasurableSet[(natural X q).know n] E ↔ Past n E := by
  change Past ⌊(n:Time)⌋₊ E ↔ _
  rw [Nat.floor_natCast]

/-- On any probability law of integer paths, holding each row
for one unit of time gives a measurable random history. -/
def canonical (μ : Measure (Path X q)) [IsProbabilityMeasure μ] :
    RandomHistory (Path X q) X (Word q) where
  law := μ
  prob := inferInstance
  path := hold
  measurable := measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun t =>
    Strong.read_point ⌊t⌋₊ x

end
end Gacs.Paper
