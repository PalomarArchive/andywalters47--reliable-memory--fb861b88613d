module

public import Gacs.Paper.Uniform.LiveSeal

/-! §§18.1–4, 19.3. The inter-colony channels here send one equal-width
field from [0,Q) to the identical address in the adjacent colony.
Every real post therefore has From = To < Q. At writeback erase a
different address pair as ill-formed. In §19.3 only the guarded sender's
age lane also clears a candidate outside §18.4's two-Q reservation band. The raw replay mode and the two
local §19.11 courier fields have no additional test. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve

def indexed (s : Level) (z : Stamp) := z.origin = z.target ∧ z.target < s.Q

instance (s : Level) (z : Stamp) : Decidable (indexed s z) := by
  unfold indexed
  infer_instance

def keyed (s : Level) (a : Letter) := ∀ z, a = some z → indexed s z

def fence (s : Level) : Reading → Letter → Letter
  | .literal, a => a
  | .guarded, none => none
  | .guarded, some z => if indexed s z then some z else none

def fencedRack (s : Level) (mode : Reading) (i : Ten.Input Card) : Rack :=
  fun k l f => ageSeal s f l i.center.here mode (fence s mode (sent s mode i k l f))

variable {s : Level} {a : Letter}

theorem keyed_fence (s : Level) (a : Letter) : keyed s (fence s .guarded a) := by
  intro z h
  cases a with
  | none => contradiction
  | some p =>
    rw [fence] at h
    split at h
    · rename_i ok
      cases h
      exact ok
    contradiction

theorem fence_id (good : keyed s a) : fence s .guarded a = a := by
  cases a with
  | none => rfl
  | some z => exact ite_eq_left (good _ rfl)

theorem fence_some {z : Stamp} :
    fence s .guarded a = some z ↔ a = some z ∧ indexed s z := by
  constructor
  · intro h
    have ok := keyed_fence _ _ z h
    refine ⟨?_,ok⟩
    cases a with
    | none => contradiction
    | some t =>
      rw [fence] at h
      split at h
      · exact h
      contradiction
  rintro ⟨rfl,h⟩
  exact ite_eq_left h

theorem raw_rack (s : Level) (i : Ten.Input Card) :
    fencedRack s .literal i = sent s .literal i := rfl

end Gacs.Paper.Uniform.Live
