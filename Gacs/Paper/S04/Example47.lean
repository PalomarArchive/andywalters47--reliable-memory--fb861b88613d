module

public import Gacs.Paper.S04.Colonies

/-! Example 4.7, p. 27. The decoder tests zero versus nonzero
addresses, not exact synchrony of all thirty-one addresses.
The otherwise unspecified bits have a fixed fill, which can
in particular be the all-zero fill suggested in the text. -/

@[expose] public section

namespace Gacs.Paper.Example47
open Gacs.Strong (Word Field read)
open scoped Classical
noncomputable section

abbrev Letter := Word 12
abbrev Chunk := Block Letter 31

def blank : Letter := fun _ => false
def vacancy : Vacancy Letter := ⟨{blank},blank,rfl⟩
def addr : Addr 12 5 31 := ⟨interval 12 0 5 (by decide) (by decide),by decide⟩
def info : Field 12 1 := interval 12 11 12 (by decide) (by decide)

def encode (fill r : Letter) (i : Fin 31) (j : Fin 12) :=
  if j.val < 5 then i.val.testBit j.val
  else if j.val = 11 then
    if h : i.val < 12 then r ⟨i.val,h⟩ else fill j
  else fill j

def normal (s : Chunk) :=
  atAddress addr (s 0) 0 ∧ ∀ i, i ≠ 0 → ¬atAddress addr (s i) 0

def decode (s : Chunk) : Letter :=
  if normal s then fun j => read info (s ⟨j.val,by omega⟩) 0 else blank

/-- Every encoded child has its correct five-bit address. -/
theorem addressed (fill r : Letter) (i : Fin 31) :
    atAddress addr (encode fill r i) i := by
  funext j
  change encode fill r i ⟨0+j.val,by omega⟩ = i.val.testBit j.val
  simp [encode,j.isLt]

/-- The first twelve final bits reproduce the corresponding
bits of the parent, with no dependence on the other fields. -/
theorem stored (fill r : Letter) (j : Fin 12) :
    read info (encode fill r ⟨j.val,by omega⟩) 0 = r j := by
  change encode fill r ⟨j.val,by omega⟩ 11 = r j
  simp [encode,j.isLt]

/-- Every encoded word passes the normality test. -/
theorem normal_word (fill r : Letter) : normal (encode fill r) :=
  ⟨addressed _ _ 0,fun i ne e => ne (address_unique (addressed fill r i) e)⟩

/-- The address test followed by extraction is a left inverse
of the distributed encoding, for every parent and fixed fill. -/
theorem roundtrip (fill r : Letter) : decode (encode fill r) = r := by
  rw [decode,ite_eq_left (normal_word fill r)]
  exact funext (stored fill r)

def code (fill : Letter) : BlockCode Letter Letter 31 :=
  ⟨encode fill,decode,roundtrip fill⟩

/-- Nonblank decoding in Definition 4.5 implies the normality
test of Example 4.7. The converse need not hold for blank data. -/
theorem normal_of_accepted {fill : Letter} {s : Chunk}
    (h : accepted (code fill) vacancy s) : normal s := by
  by_contra bad
  exact h (show decode s = blank from ite_eq_right bad)

/-- A normal word for the all-zero parent passes the address
test while its decoded word is the distinguished blank. -/
theorem distinction (fill : Letter) :
    normal (encode fill blank) ∧ ¬accepted (code fill) vacancy (encode fill blank) :=
  ⟨normal_word _ _,fun h => h (roundtrip fill blank)⟩

end
end Gacs.Paper.Example47
