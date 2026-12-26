module

public import Gacs.Paper.Physical.Page
public import Gacs.Paper.Uniform.LiveGeometry
public import Gacs.Paper.Uniform.Price

/-! §19.5 → physical bottom. The header is fixed by the literal program and configuration parameters. Argument positions can read only one previously charged local bit. -/

@[expose] public section

namespace Gacs.Paper.Physical
open Eleven Twelve Frontier Gacs.Paper.Uniform Uniform.Live
open Strong (Word)
open scoped Classical
noncomputable section

variable {s : Level}

open Nine

def headBits (s : Level) (P : Rules) :=
  Process.startText P ++ text P (Template.settings s (slots s))

def geometry (s : Level) (P : Rules) : Desk.Geometry :=
  ⟨1+(headBits s P).length, Binary.width s.next + (slots s).utility,
   Upper.total s (slots s)⟩

def space (s : Level) (P : Rules) :=
  lengthBound P (text P (Template.settings s (slots s))).length (Upper.total s (slots s)) + 1

/-- The physical alphabet is fixed, so its own source text and
numbered parameter directory are constants. A cell can address
one bit. The dynamic input is not part of that constant. -/
def symbol (s : Level) (P : Rules) (i : ℕ) (held : Bool) : Gacs.Paper.Letter :=
  let q := (geometry s P).word
  let k := i-1
  if k < (headBits s P).length then binaryLetter ((headBits s P)[k]?.getD false)
  else if k < (headBits s P).length + 3*q then binaryLetter held else .star

def reset (s : Level) (P : Rules) (i : ℕ) (held : Bool) : Nine.Full Uniform.device.work :=
  if 0 < i ∧ i < space s P then
    initialized _ (symbol s P i held)
  else wall _

/-- Correct physical setup at any valid address requires
a held bit only for the input portion of the tape. No advice
about the computation's result enters the old cells. -/
theorem installed (s : Level) (P : Rules) (i : ℕ) (held : Bool)
    (r : Strong.Triple (Upper.total s (slots s)))
    (read : (geometry s P).base ≤ i → i < (geometry s P).reach →
       (inputsOf r)[i-(geometry s P).base]? = some held) :
    reset s P i held = setup (bigger Uniform.device.work)
      (Nine.letters (headBits s P ++ inputsOf r)) (space s P) i := by
  have size : (inputsOf r).length = 3*(geometry s P).word := by
    simp only [inputsOf,List.length_append,List.length_ofFn]
    change _ = 3 * Upper.total s (slots s)
    omega
  have n : (geometry s P).base = 1+(headBits s P).length := rfl
  rw [reset,setup]
  by_cases g : 0 < i ∧ i < space s P
  · rw [ite_eq_left g,ite_eq_left (by omega)]
    congr 1
    rw [show ((i:ℤ)-1).toNat = i-1 by omega,Nine.letters,List.getElem?_map,symbol]
    split
    · rename_i h
      rw [List.getElem?_append_left h,List.getElem?_eq_getElem h]
      rfl
    rename_i h
    rw [List.getElem?_append_right (by omega)]
    split
    · rename_i r₀
      have f := read (by omega) (by unfold Desk.Geometry.reach; omega)
      rw [show i-1-(headBits s P).length = i-(geometry s P).base by omega,f]
      rfl
    rw [List.getElem?_eq_none (by omega)]
    rfl
  rw [ite_eq_right g,ite_eq_right (by omega)]

end
end Gacs.Paper.Physical
