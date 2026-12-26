module

public import Gacs.Paper.Uniform.FixedField

/-! I → §19.5. Read the low fixed field from each actual bus,
first suppressing precisely the two hidden neighbor classes.
Every expression is valid even for undersized utility fields.
The width bound is used only in the write-back consequence. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Table
open Nine Twelve Frontier
open Strong (Word)
open scoped Classical
noncomputable section

def body (k : Direction) (x : Sample) : Upper.Raw x.bottom x.slots :=
  match k with
  | .left => x.data.side false
  | .center => x.data.center
  | .right => x.data.side true

def data (k : Direction) (x : Sample) :=
  Nat.ofBits ((x.slots.bus x.bottom).utilityOfAux (body k x).2.2)

private theorem load_bit {s : Level} (b : Bus s) (t : Word b.control) (a : Word b.aux)
    (z : Bool) (h : Bool → Bool) (i : Fin b.utility) :
    b.load t a z h (Fin.castAdd b.tail (Fin.natAdd b.control i)) = b.utilityOfAux a i := by
  simp only [Bus.load,Bus.fields,Bus.tail,Fin.append_left,Fin.append_right]

theorem raw (k : Direction) (x : Sample) :
    asNat (bits (Nine.cell x.triple k) (Binary.width x.s) x.trailer) = data k x := by
  have e : bits (Nine.cell x.triple k) (Binary.width x.s) x.trailer =
      List.ofFn ((x.slots.bus x.bottom).utilityOfAux (body k x).2.2) := by
    have h := atUtility.room x
    have z : x.trailer-Binary.width x.s = x.slots.utility := Nat.add_sub_cancel_left _ _
    apply List.ext_getElem
    · rw [slice_size _ _ _ h,List.length_ofFn,z]; rfl
    intro i _ p
    rw [List.length_ofFn] at p
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem,slice_bit _ _ _ h i (by rw [z]; exact p),List.getElem_ofFn]
    let b := x.slots.bus x.bottom
    change some (Nine.cell x.triple k (Fin.castAdd b.tail
      (Fin.natAdd b.control (⟨i,p⟩ : Fin b.utility)))) = _
    have pi : i < b.utility := p
    cases k <;> exact congrArg some (load_bit b _ _ _ _ ⟨i,pi⟩)
  rw [e,asNat_fn]; rfl

def unmasked (k : Direction) : Num 1 (data k) :=
  (fetch k atControl atUtility).rename (raw k)

private theorem empty (n : ℕ) : Nat.ofBits (n := n) (fun _ => false) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  by_cases h : i < n
  · exact Nat.testBit_ofBits_lt _ _ h
  exact Nat.testBit_ofBits_ge _ _ (by omega)

theorem picked (j : Bool) (x : Sample) :
    (if (x.old.side j).2.kind.live then
      Nat.ofBits ((x.slots.bus x.bottom).utilityOfAux (x.data.side j).2.2)
    else 0) =
      Nat.ofBits ((x.slots.bus x.bottom).utilityOfAux (x.blur.data.side j).2.2) := by
  let L := Upper.alphabet x.bottom.next (Upper.aux x.bottom x.slots)
  have h : (x.old.side j).2.kind.live ↔ Fourteen.seenLetter L (x.data.side j) := Iff.rfl
  by_cases p : (x.old.side j).2.kind.live
  · rw [ite_eq_left p]
    have t : x.blur.data.side j = x.data.side j := ite_eq_left (h.mp p)
    rw [t]
  rw [ite_eq_right p]
  have t : x.blur.data.side j = L.vacancy.vac := ite_eq_right (mt h.mpr p)
  rw [t]
  exact (empty _).symm

def masked (k : Direction) : Num 27 (fun x => data k x.blur) :=
  match k with
  | .center => copied.widen
  | .left => (choose (oldLive false) (unmasked .left).widen (Num.lit 0)).rename (picked false)
  | .right => (choose (oldLive true) (unmasked .right).widen (Num.lit 0)).rename (picked true)

variable (α : Type) [Fintype α] [Nonempty α]
def atPort (k : Direction) (x : Sample) := low α (data k x)

def old (k : Direction) : Wire 29 (fun x => atPort α k x.blur) :=
  digit (masked k)

end
end Gacs.Paper.Uniform.Template.Table

