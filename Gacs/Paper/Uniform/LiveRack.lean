module

public import Gacs.Paper.Uniform.LiveLetters

/-! I → F. Literal names of all five §19.3 fields on
both directed edges. Each of the twenty messages has its
own complete source, destination, age and flags. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Access
open Twelve Template
open Digits
local infixr:65 " ⋄ " => Digits.both
open scoped Classical
noncomputable section

def stamp (x : Sample) := (Store.header x.s).optional
def fields (x : Sample) : Digits (Field → Letter) :=
  (stamp x ⋄ stamp x ⋄ stamp x ⋄ stamp x ⋄ stamp x).via
    (fun f => (f .age,f .doomed,f .newborn,f .util,f .pay))
    (fun (a,b,c,d,e) f => match f with
      | .age => a
      | .doomed => b
      | .newborn => c
      | .util => d
      | .pay => e) (by intro x; funext f; cases f <;> rfl)

variable (m : ℕ)
def five : Power m 4 fields :=
  ((Sizes.letter m).power 5).change (by
    intro x _
    rw [← pow_mul]
    congr 1
    simp only [fields,Digits.via,Digits.both,stamp]; omega)

def ten : Power m 5 (fun x => (fields x).pair) :=
  ((five m).power 2).change (by
    intro x _
    rw [← pow_mul]
    congr 1
    exact Nat.mul_two _)

def atLine (q : Nine.Direction) (k land : Bool) :
    Inlet m 43 fields (fun x => (memory q x).rack k land) :=
  Inlet.pair (five m).widen (Inlet.pair (ten m).widen
    (RegisterIn.atPort m q).rack k) land

def channel (q : Nine.Direction) (k land : Bool) (f : Field) :
    Packet m 63 (fun x => (memory q x).rack k land f) := by
  let a := atLine m q k land
  let z x := (memory q x).rack k land
  let t := a.map
    (B := fun x => stamp x ⋄ stamp x ⋄ stamp x ⋄ stamp x ⋄ stamp x)
    (b := fun x => (z x .age,z x .doomed,z x .newborn,z x .util,z x .pay))
    (fun _ u => (u .age,u .doomed,u .newborn,u .util,u .pay))
    (fun _ _ => rfl) (fun _ => rfl)
  let t₁ := Inlet.separate stamp (fun x => stamp x ⋄ stamp x ⋄ stamp x ⋄ stamp x)
    (fun x => z x .age) (fun x => (z x .doomed,z x .newborn,z x .util,z x .pay))
    ((Sizes.letter m).widen (e := 43)) t
  let t₂ := Inlet.separate stamp (fun x => stamp x ⋄ stamp x ⋄ stamp x)
    (fun x => z x .doomed) (fun x => (z x .newborn,z x .util,z x .pay))
    ((Sizes.letter m).widen (e := 44)) t₁.2
  let t₃ := Inlet.separate stamp (fun x => stamp x ⋄ stamp x)
    (fun x => z x .newborn) (fun x => (z x .util,z x .pay))
    ((Sizes.letter m).widen (e := 45)) t₂.2
  let t₄ := Inlet.separate stamp stamp (fun x => z x .util) (fun x => z x .pay)
    ((Sizes.letter m).widen (e := 46)) t₃.2
  apply Packet.unpack
  cases f
  · exact t₁.1.widen
  · exact t₂.1.widen
  · exact t₃.1.widen
  · exact t₄.1
  exact t₄.2

def sideChannel (j k land : Bool) (f : Field) :
    Packet m 67 (fun x => (side j x).old.rack k land f) :=
  (Packet.choose (p := on j) (shown m j)
    (channel m (direction j) k land f).widen Packet.absent).rename (by
      intro x
      rw [screened]
      split <;> rfl)

def lineOut (v : Sample → Field → Letter)
    (c : ∀ f, Packet m 170 (fun x => v x f)) :
    Encoded m 177 fields v :=
  let p := (Sizes.letter m).widen (e := 176)
  Form.cons (c .age).pack p (Form.cons (c .doomed).pack p
    (Form.cons (c .newborn).pack p (Form.cons (c .util).pack p
      (c .pay).pack.widen)))

def rackOut (v : Sample → Rack)
    (c : ∀ k l f, Packet m 170 (fun x => v x k l f)) :
    Encoded m 179 (fun x => Store.rack x.s) v :=
  let sub (k : Bool) := Form.cons
    (lineOut m (fun x => v x k false) (c k false)) (five m).widen
    ((lineOut m (fun x => v x k true) (c k true)).widen (e := 178))
  Form.cons (sub false) (ten m).widen (sub true).widen

end
end Gacs.Paper.Uniform.Live.Access
