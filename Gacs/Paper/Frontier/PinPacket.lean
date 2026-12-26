module

public import Gacs.Paper.Frontier.PhysicalRead

/-! §19.5. The scalar factor has one stripe at the original systematic and check addresses. The one scalar lane through Rand has the original pitch and zero padding. The number of payload packets remains unchanged, each with no information coordinates. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open Eleven Twelve Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Parity
open Seventeen Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section
namespace Ribbon
open Parity.Height
variable {s : Level} {r : ℕ}


abbrev ScalarData (s : Level) (r : ℕ) := Block (RS.Stripes.Row 1 (degree s r)) (checks s)
abbrev EmptyData (s : Level) (r : ℕ) := Block (RS.Stripes.Row 1 (degree s r)) 0
abbrev Solo (s : Level) := WidthZero.thin (Physical.slots s)

def point (t : ScalarData s r) (x : Index s r) :=
  RS.Stripes.stripe (t (cell x).1) 0 (cell x).2

def pins (f : Index s r → Bool) : ScalarData s r :=
  fun i => RS.Stripes.bundle fun _ k => f (finProdFinEquiv (i,k))

theorem point_pins (f : Index s r → Bool) (x : Index s r) : point (pins f) x = f x := by
  rw [point,pins,RS.Stripes.stripe_bundle]
  exact congrArg f (finProdFinEquiv.apply_symm_apply x)

def front (room : Room s r) (t : ScalarData s r) : LetterRead.HeadWord s (Solo s) :=
  fun i => point t (Fin.castLE room i)

def putRand (room : Room s r) (b : Bool) (t : ScalarData s r) : ScalarData s r :=
  let k := Fin.castLE room (Fin.natAdd (Binary.width s.next+(Solo s).utility) 0)
  pins (fun i => if i = k then b else point t i)

theorem sample (room : Room s r) (b : Bool) (t : ScalarData s r) :
    LetterRead.draw s (Solo s) (front room (putRand room b t)) = b := by
  rw [LetterRead.draw,front,putRand]
  erw [point_pins,ite_eq_left rfl]

def scalarWord (s : Level) (r : ℕ) (w : LetterRead.HeadWord s (Solo s)) : ScalarData s r :=
  pins fun i => Upper.readBit w i.val

def scalarInput (s : Level) (r : ℕ) (z : Upper.Raw s (Solo s)) : ScalarData s r :=
  scalarWord s r (Desk.narrow z)

theorem recover (room : Room s r) (z : Upper.Raw s (Solo s)) :
    front room (scalarInput s r z) = Desk.narrow z := by
  funext i
  rw [front,scalarInput,scalarWord,point_pins]
  change Upper.readBit _ i.val = _
  rw [Upper.readBit,dite_eq_left i.isLt]

def emptyPacket (s : Level) (r : ℕ) : EmptyData s r := fun j => Fin.elim0 j

theorem dummyRoom (s : Level) (ok : Scale s.plan r) :
    0+2*4+1 ≤ 2 ^ RS.width (degree s r) := by
  have a := Height.header_room s ok
  omega


end Ribbon
end
end Gacs.Paper.Frontier

