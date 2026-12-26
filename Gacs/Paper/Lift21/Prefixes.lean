module

public import Gacs.Paper.Lift21.Coins

/-! C ← 21.11. Part 3 requires stopped choices even off the clean trajectories. Use the finite raw prefixes of the original process to make that extension. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} (S : Finset ℤ) (t : Time)
    {w v z : Sample b}

def agrees (w v : Sample b) :=
  ∀ i ≤ ⌊t⌋₊, ∀ x ∈ S, w i x = v i x

variable {S t}

/-- The observation horizon may be shortened. -/
theorem agrees.cut (h : agrees S t w v) {s : Time} (l : s ≤ t) : agrees S s w v :=
  fun i d => h i (d.trans (Nat.floor_mono l))

/-- Matching prefixes in the same observation strip compose. -/
theorem agrees.join (a : agrees S t w v) (d : agrees S t v z) : agrees S t w z :=
  fun i l x r => (a i l x r).trans (d i l x r)

/-- The finite prefix comparison is symmetric. -/
theorem agrees.flip (h : agrees S t w v) : agrees S t v w :=
  fun i l x r => (h i l x r).symm

variable (b S t)

abbrev Record := Fin (⌊t⌋₊+1) → ↥S → Strong.Word (b.q+1)

def read (w : Sample b) : Record b S t := fun i x => w i.val x.val
def extend (r : Record b S t) : Sample b := fun i x =>
  if h : i < ⌊t⌋₊+1 then
    if g : x ∈ S then r ⟨i,h⟩ ⟨x,g⟩ else fun _ => false
  else fun _ => false

variable {b S t}

/-- Every raw trace has a representative determined by its finite prefix. -/
theorem agrees_extend (w : Sample b) : agrees S t (extend b S t (read b S t w)) w := by
  intro i h x k
  simp [extend,read,Nat.lt_succ_of_le h,k]

/-- A rule determined locally through a bounded date has finite range,
even if the codomain contains real dates. -/
theorem finite_values {α : Type} {f : Sample b → α}
    (h : ∀ w v, agrees S t w v → f w = f v) : (Set.range f).Finite := by
  apply (Set.finite_range (fun r => f (extend b S t r))).subset
  rintro _ ⟨w,rfl⟩
  exact ⟨read b S t w,h _ _ (agrees_extend _)⟩

/-- Any decision constant on agreeing prefixes is measurable in the
original physical filtration. No measurability of a class of admissible
continuations is required. -/
theorem prefix_event {E : Set (Sample b)}
    (h : ∀ w v, agrees S t w v → w ∈ E → v ∈ E) :
    MeasurableSet[Seven.filtration (b.q+1) t] E := by
  change Strong.Past ⌊t⌋₊ E
  refine ⟨?_,fun w v e => h _ _ fun i l x _ => congrFun (e i l) x⟩
  have eq : E = ⋃ r : Record b S t, ⋃ (_ : extend b S t r ∈ E),
      {w | read b S t w = r} := by
    ext w
    constructor
    · intro d
      exact Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr
        ⟨h _ _ (agrees_extend w).flip d,rfl⟩⟩
    · intro d
      obtain ⟨r,z⟩ := Set.mem_iUnion.mp d
      obtain ⟨k,p⟩ := Set.mem_iUnion.mp z
      change read b S t w = r at p
      subst r
      exact h _ _ (agrees_extend _) k
  rw [eq]
  apply MeasurableSet.iUnion
  intro r
  apply MeasurableSet.iUnion
  intro _
  have all : {w | read b S t w = r} =
      ⋂ i, ⋂ x, {w : Sample b | w i.val x.val = r i x} := by
    ext w
    simp [read,funext_iff]
  rw [all]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun x =>
    measurableSet_eq_fun (Strong.read_point i.val x.val) measurable_const

end
end Gacs.Paper.Lift21
