module

public import Gacs.Paper.Frontier.ScalarStep
public import Gacs.Paper.Uniform.LiveScalarPublish

/-! §19.5. Pull the actual scalar code of the protected passes through the reader at every floor. Exactly one old lower register per coordinate is sampled, without checking unrelated broad lanes. -/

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


open Live.Access Live.Desk Live.Desk.Wave Live.Systematic
open RS

def padded (s : Level) (r : ℕ) (z : Upper.Raw s (Solo s))
    (g : Fin (checks s)) (k : Scalar.Bits s r) :=
  Upper.readBit (Desk.narrow z) (Scalar.index s g.val k.val)

def symbols (s : Level) (ok : Scale s.plan r) (z : Upper.Raw s (Solo s)) :=
  (RS.binaryCode (n:=checks s) (t:=4) (degree s r) (header_room s ok)).encode
    (padded s r z)

theorem labels (ok : Scale s.plan r) (z : Upper.Raw s (Solo s)) :
    Stripes.split (scalarInput s r z) 0 = padded s r z := by
  funext g k
  rw [Stripes.split,scalarInput,scalarWord,pins,Stripes.stripe_bundle,padded]
  congr 1
  change k.val + RS.width (degree s r) * g.val = _
  have a := congrArg (· * g.val) (Height.width s ok)
  rw [Nat.add_comm,show RS.width (degree s r)*g.val = 54*s.P*g.val from a]
  rfl

variable {P : Tower} {n : ℕ} (ok : Scale P.plan r)
    (w : Block (P.floor n).S (P.lev n).Q) (z : (P.floor (n+1)).S)

def printed :=
  ∀ (g : Scalar.Symbols (P.lev n)) (k : Scalar.Bits (P.lev n) r),
    (sites P n w (Scalar.index (P.lev n) g.val k.val)).narrow
      (Slot.box Slot.util (Scalar.rail (P.lev n) g)) = symbols (P.lev n) ok z g k

theorem readCell (g : Scalar.Symbols (P.lev n)) (k : Scalar.Bits (P.lev n) r) :
    Stripes.stripe ((utilPacket P n ok).read w g) (0 : Fin 1) k =
    (sites P n w (Scalar.index (P.lev n) g.val k.val)).narrow
      (Slot.box Slot.util (Scalar.rail (P.lev n) g)) := by
  let s := P.lev n
  change Stripes.stripe ((Header.read (checks s) (degree s r) (RS.width (degree s r))
    (Live.low Slot.util) (Live.high Slot.util) 0 (narrowRows (sites P n w))) g) 0 k = _
  rw [Header.read,Stripes.stripe_bundle]
  dsimp only [narrowRows]
  rw [show RS.width (degree s r)*g.val = 54*s.P*g.val from congrArg (· * g.val) (Height.width s ok)]
  by_cases e : g.val < checks s
  · rw [ite_eq_left e]
    erw [Scalar.rail,decide_eq_false (not_not.mpr e)]
    rfl
  rw [ite_eq_right e]
  erw [Scalar.rail,decide_eq_true e]
  rfl

theorem installed (h : printed ok w z) : encoded ok w z := by
  let s := P.lev n
  let a := Header.read (checks s) (degree s r) (RS.width (degree s r))
    (Live.low Slot.util) (Live.high Slot.util) 0 (narrowRows (sites P n w))
  let b := scalarInput s r z
  change a = Stripes.encode (degree s r) (Header.identity (checks s) 1) (header_room s ok) b
  funext g
  apply Stripes.equal
  intro j
  have one : j = 0 := Subsingleton.elim _ _
  rw [one]
  funext k
  rw [Stripes.encode,Stripes.parallel,Stripes.stripe_bundle]
  have eq := labels (s:=s) ok z
  change Stripes.split b 0 = _ at eq
  rw [eq]
  exact (readCell ok w g k).trans (h g k)


end Ribbon
end
end Gacs.Paper.Frontier

