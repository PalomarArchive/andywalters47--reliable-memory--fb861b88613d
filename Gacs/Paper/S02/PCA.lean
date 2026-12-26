module

public import Gacs.Paper.S02.Events
public import Gacs.Strong.Unique
public import Gacs.Strong.Redraw

/-! Gács, math/0003117v2, §2.3, Definition 2.14 and (2.8).
Conditional probabilities are specified by integrating against
every event in the preceding filtration. Sites in a simultaneous
test are distinct, with no restriction on overlap of their inputs. -/

@[expose] public section

namespace Gacs.Paper
open MeasureTheory
open Gacs.Strong (Word Field Triple Table Runs Path line Past localRow)
noncomputable section

variable {Ω X : Type} [MeasurableSpace Ω] {q : ℕ}

def noisy (P : Table q) := ∀ s r, 0 < P.entry r s

/-- The paper's noisy matrix condition is the positive-rate
condition in the reviewed discrete probability library. -/
theorem noisy_iff (P : Table q) : noisy P ↔ Strong.Positive P :=
  ⟨fun e r s => e s r,fun e s r => e r s⟩

variable [Add X] [Sub X] [One X]

def transition (P : Table q) (h : History X (Word q)) (s : Word q) (x : X) (t : Time) :=
  P.entry (triple (atTime h t) x) s

def conditionalRow (P : Table q) (η : RandomHistory Ω X (Word q)) (n : ℕ)
    (I : Finset X) (y : X → Word q) (ω : Ω) :=
  ∏ x ∈ I, transition P (η.path ω) (y x) x n

def successor (η : RandomHistory Ω X (Word q)) (n : ℕ)
    (I : Finset X) (y : X → Word q) :=
  {ω | ∀ x ∈ I, η.path ω x (n+1) = y x}

structure PCA (P : Table q) (η : RandomHistory Ω X (Word q))
    (A : Filtration η.path) : Prop where
  held : ∀ ω, discrete (η.path ω)
  known : ∀ (n : ℕ) I y, Measurable[A.know n] (conditionalRow P η n I y)
  product : ∀ (n : ℕ) I y E, MeasurableSet[A.know n] E →
    η.law.real (E ∩ successor η n I y) = ∫ ω in E, conditionalRow P η n I y ω ∂η.law

variable {P : Table q} {a : Word q} {μ : Measure (Path ℤ q)}

/-- The three coordinates in the reviewed line neighborhood
give (2.8) on every held history, for every integer date. -/
theorem transition_line (w : Path ℤ q) (s : Word q) (x : ℤ) (n : ℕ) :
    transition P (hold w) s x n = P.entry (localRow line w n x) s := by
  simp only [transition,triple,atTime,hold,Nat.floor_natCast]
  rfl

/-- With the ordinary filtration even the endpoint state
of row n is available for the transition to row n+1. -/
theorem know_row (x : ℤ) (n : ℕ) :
    Measurable[(natural ℤ q).know n] (fun w : Path ℤ q => w n x) := by
  intro B h
  rw [past_iff]
  refine ⟨h.preimage (Strong.read_point n x),?_⟩
  intro w u e v
  change u n x ∈ B
  rw [← e n le_rfl]
  exact v

variable [IsProbabilityMeasure μ]

/-- The real-time notation for a simultaneous output event
is exactly the finite next-row event of the reviewed file. -/
theorem successor_eq (n : ℕ) (I : Finset ℤ) (y : ℤ → Word q) :
    successor (canonical μ) n I y = Strong.output n I y := by
  simp only [successor,canonical,hold,Strong.output,Nat.floor_add_one (zero_le :
    (0:Time) ≤ n),Nat.floor_natCast]

/-- The transition probability product is measurable in the
preceding sigma-field, including when the triples overlap. -/
theorem conditional_known (n : ℕ) (I : Finset ℤ) (y : ℤ → Word q) :
    Measurable[(natural ℤ q).know n] (conditionalRow P (canonical μ) n I y) := by
  change Measurable[(natural ℤ q).know n]
    (fun w => ∏ x ∈ I, transition P (hold w) (y x) x n)
  simp only [transition_line]
  apply Finset.measurable_prod
  intro x _
  exact (measurable_of_finite (fun r => P.entry r (y x))).comp
    ((know_row (x-1) n).prodMk ((know_row x n).prodMk (know_row (x+1) n)))

/-- For a constant starting word, Definition 2.14 with the
canonical filtration is equivalent to the reviewed path law.
There is no independence assumption on distinct times. -/
theorem pca_iff :
    Runs line P a μ ↔ (∀ᵐ w ∂μ, w 0 = fun _ => a) ∧
      PCA P (canonical μ) (natural ℤ q) := by
  constructor
  · intro r
    refine ⟨r.2.1,fun w => held_discrete w,conditional_known,?_⟩
    intro n I y E h
    rw [successor_eq]
    simp only [canonical,conditionalRow,transition_line]
    exact r.2.2 n I y E ((past_iff n E).mp h)
  · rintro ⟨start,r⟩
    refine ⟨inferInstance,start,?_⟩
    intro n I y E h
    have b := r.product n I y E ((past_iff n E).mpr h)
    rw [successor_eq] at b
    simp only [canonical,conditionalRow,transition_line] at b
    exact b

end
end Gacs.Paper
