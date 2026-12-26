module

public import Gacs.Paper.S14.AllActive

/-! Explicit simultaneous views of all the structural
fields covered above, on one common line. The witness
uses no neighboring assignments inconsistent with
that line. Auxiliary fields may vary freely each time. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level} (a : Age s)

/-- The unused auxiliary records can be chosen
uniformly. This witness needs no data from any
other hypothesis. -/
def ancillary (s : Level) : Repair s :=
  ⟨⟨jointCell s false,fun _ => count 1,⟨false,fun _ => false⟩,
    fun _ => .latent,fun _ => loaded p₀⟩,0,false,fun _ => count 1⟩

def fullTile (u : ℤ → Repair s) (z : ℤ) : Repair s :=
  {u z with toActor := {(u z).toActor with toCell := tile a reach z},healing := 0}

def atBody {T : Type} (c : ℤ → T) (z : ℤ) : Input T :=
  ⟨c z,fun j => c (z+sign j),fun _ => true⟩

def sproutLine (u : ℤ → Repair s) (e : ℤ → Ends s) (d : ℤ → Bool) (z : ℤ) :
    Sprout s :=
  ⟨(fullTile a u z).toActor,e z,d z⟩

/-- The full-line views, including the actual
actor, sprout and repair records, satisfy all the
guard conclusions at once at every site. Nowhere
is there an exposed cell to terminate a backward path. -/
theorem line_halts (h : offstage s a.val) (r : Time) (u : ℤ → Repair s)
    (e : ℤ → Ends s) (d : ℤ → Bool) (z : ℤ) :
    let v := atBody (fullTile a u) z
    let w := atBody (sproutLine a u e d) z
    Halted v w r ∧ (∀ j, ¬ exposed (repairCells v) j) ∧ v.center.age = a ∧
      (localCoord s z = 0 → v.center.frozen.val = (reach:ℤ)-1) := by
  refine ⟨all_active _ _ a z r rfl rfl h (fun _ => rfl),tile_unexposed a reach z,
    rfl,?_⟩
  intro b
  change (ramp reach (localCoord s z)).val = _
  rw [b,(ramp_origin _ 0).2]

/-- At the center of the first colony the
mark persists at a stable age far from a work cut.
The witnesses are concrete even if no auxiliary
facts or timer recurrences are supplied. -/
theorem stalled_line (s : Level) (r : Time) :
    ∃ u : ℤ → Repair s, ∃ v : ℤ → Sprout s,
      (u (center s)).frozen.val ≠ 0 ∧
      ∀ z, Halted (atBody u z) (atBody v z) r ∧
        (∀ j, ¬ exposed (repairCells (atBody u z)) j) ∧
        2*s.Q < (u z).age.val ∧ (u z).age.val+2*s.Q < s.U-1 ∧
        stable s (u z).age.val := by
  let u := fun _ : ℤ => ancillary s
  let e := fun _ : ℤ => fun _ : Bool => centerAddress s
  let d := fun _ : ℤ => false
  obtain ⟨k,l,m,b⟩ := late_window s
  have f := line_halts (late s) (Or.inr b) r u e d
  refine ⟨fullTile (late s) u,sproutLine (late s) u e d,?_,
    fun z => ⟨(f z).1,(f z).2.1,k,l,m⟩⟩
  have h := (stages s).1
  have q : localCoord s (center s) = 0 := by
    unfold localCoord residueAt center
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have g := (f (center s)).2.2.2 q
  exact ne_of_eq_of_ne g (by decide)

end
end Gacs.Paper.Fourteen
