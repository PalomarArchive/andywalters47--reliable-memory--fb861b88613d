module

public import Gacs.Paper.S09.Rules

/-! Notation 9.5 and Definition 9.6. Fields at this point are literal bit segments,
with endpoints fixed or obtained from the old-state fields.
The correctness claims for a write require valid indices and
the exact width of the supplied bits. -/

@[expose] public section

namespace Gacs.Paper.Nine

open scoped Classical
noncomputable section

open Gacs.Strong (Word Triple)

abbrev Bits := List Bool

variable {q : ℕ}

def bits (w : Word q) (a b : ℕ) := ((List.ofFn w).drop a).take (b-a)

def put (w : Word q) (a b : ℕ) (data : Bits) : Word q := fun i =>
  if a ≤ i.val ∧ i.val < b then data[i.val-a]?.getD (w i) else w i

/-- A segment [a,b) inside the word has b−a bits. -/
theorem slice_size (w : Word q) (a b : ℕ) (e : b ≤ q) :
    (bits w a b).length = b-a := by
  simp only [bits,List.length_take,List.length_drop,List.length_ofFn]
  omega

/-- A read at a valid offset is the specified bit of the word. -/
theorem slice_bit (w : Word q) (a b : ℕ) (e : b ≤ q) (j : ℕ) (l : j < b-a) :
    (bits w a b)[j]? = some (w ⟨a+j,by omega⟩) := by
  rw [List.getElem?_eq_getElem (by rw [slice_size _ _ _ e]; exact l)]
  simp [bits]

/-- On a fixed nonempty segment the list operation coincides
with the paper's earlier (2.7) field projection. -/
theorem fixed_bits (w : Word q) {a b : ℕ} (l : a < b) (e : b ≤ q) :
    bits w a b = List.ofFn (Strong.read (interval q a b l e) w) := by
  apply List.ext_getElem
  · rw [slice_size _ _ _ e,List.length_ofFn]
  · intro j u v
    have h : j < b-a := by simpa [slice_size _ _ _ e] using u
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem u,slice_bit w a b e j h,List.getElem_ofFn]
    rfl

/-- A successful segment assignment leaves every other bit
unchanged. -/
theorem outside_write (w : Word q) (a b : ℕ) (data : Bits) (i : Fin q)
    (off : ¬(a ≤ i.val ∧ i.val < b)) : put w a b data i = w i :=
  ite_eq_right off

/-- Reading back a segment after writing the right number
of bits returns exactly the supplied data. -/
theorem read_write (w : Word q) (a b : ℕ) (e : b ≤ q) (data : Bits)
    (h : data.length = b-a) : bits (put w a b data) a b = data := by
  apply List.ext_getElem
  · rw [slice_size _ _ _ e,h]
  · intro j u v
    have l : j < b-a := h ▸ v
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem u,slice_bit _ _ _ e j l]
    simp only [put,ite_eq_left (by omega : a ≤ a+j ∧ a+j < b),
      Nat.add_sub_cancel_left,List.getElem?_eq_getElem v,Option.getD_some]

/-- Two writes to the same target use only the higher priority
value when that value fills the target. -/
theorem overwrite (w : Word q) (a b : ℕ) (u v : Bits) (h : v.length = b-a) :
    put (put w a b u) a b v = put w a b v := by
  funext i
  by_cases e : a ≤ i.val ∧ i.val < b
  · have l : i.val-a < v.length := by omega
    simp [put,e,List.getElem?_eq_getElem l]
  · simp [put,e]

structure Segment where
  first : ℕ
  past : ℕ
  deriving DecidableEq

def asNat (b : Bits) := Nat.ofBits (fun i : Fin b.length => b[i])

/-- Bit 0 is the least significant bit in a field used as
a nonnegative integer, including indirect indices. -/
theorem asNat_fn {n : ℕ} (f : Fin n → Bool) : asNat (List.ofFn f) = Nat.ofBits f := by
  have aux (b : Bits) (h : b.length = n) (e : ∀ (i : Fin n), b[i.val]'(h ▸ i.isLt) = f i) :
      asNat b = Nat.ofBits f := by
    subst n
    exact congrArg Nat.ofBits (funext e)
  exact aux _ List.length_ofFn (fun i => by simp)

inductive Endpoint
  | literal (a : ℕ)
  | indirect (j : Direction) (F : Segment)
  | frame (i : ℕ)
  deriving DecidableEq

/-- Index of a resolved field. An unbound frame name defaults
to zero, as does a missing named string. The program entry point
resolves these names against the actual parameter block first. -/
def index (r : Triple q) : Endpoint → ℕ
  | .literal i => i
  | .indirect j F => asNat (bits (cell r j) F.first F.past)
  | .frame _ => 0

structure Slice where
  first : Endpoint
  past : Endpoint
  deriving DecidableEq

def span (F : Slice) (r : Triple q) : Segment := ⟨index r F.first,index r F.past⟩
def valid (F : Slice) (r : Triple q) :=
  (span F r).first < (span F r).past ∧ (span F r).past ≤ q

structure Source where
  side : Direction
  field : Slice
  deriving DecidableEq

def source (r : Triple q) (a : Source) :=
  let f := span a.field r
  bits (cell r a.side) f.first f.past

def assign (F : Slice) (value : Triple q → Bits) : Rule (Word q) :=
  fun r u => put u (span F r).first (span F r).past (value r)

/-- Even when endpoints and inputs are selected indirectly,
they are read from the original triple at the current time. -/
theorem assignment (F : Slice) (value : Triple q → Bits) (r : Triple q) (old : Word q)
    (v : valid F r) (length : (value r).length = (span F r).past - (span F r).first) :
    bits (assign F value r old) (span F r).first (span F r).past = value r :=
  read_write _ _ _ v.2 _ length

end
end Gacs.Paper.Nine
