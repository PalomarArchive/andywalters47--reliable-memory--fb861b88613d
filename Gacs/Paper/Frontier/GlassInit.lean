module

public import Gacs.Paper.Frontier.GlassDecoded

/-! §19.5. The same systematic coordinates used by the executable reader are visible without opening a packet at an intact site. A successful mathematical decoder alone would not imply this. -/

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

variable {P : Tower} {n : ℕ} {ok : Scale P.plan r}
    {w : Block (P.floor n).S (P.lev n).Q} {z : (P.floor (n+1)).S}

theorem laid (e : encoded (p:=P) (n:=n) ok w z) : printed ok w z := by
  let s := P.lev n
  change (utilPacket P n ok).read w =
    Stripes.encode (degree s r) (Header.identity (checks s) 1) (header_room s ok)
      (scalarInput s r z) at e
  intro g k
  erw [← readCell ok w g k, e, Stripes.encode,Stripes.parallel,Stripes.stripe_bundle]
  erw [labels (s:=s) ok z]
  rfl

theorem exposed (room : Ribbon.Room (P.lev n) r)
    (e : encoded (p:=P) (n:=n) ok w z) (i : Fin (Desk.stem Access.fixed (P.lev n)+1)) :
    (sites P n w i.val).narrow 2 = Desk.narrow (s:=P.lev n) (a:=P.slots n) z i := by
  let s := P.lev n
  let a : Ribbon.Index s r := Fin.castLE room i
  obtain ⟨⟨g,k⟩,eq⟩ := finProdFinEquiv.surjective a
  have ij : Scalar.index s g.val k.val = i.val := by
    have mul := congrArg (· * g.val) (Height.width s ok)
    have b : k.val + RS.width (degree s r) * g.val = i.val := congrArg Fin.val eq
    rw [show RS.width (degree s r)*g.val = 54*s.P*g.val from mul,Nat.add_comm] at b
    exact b
  have p := laid e (Fin.castAdd (2*4) g) k
  have low : Scalar.rail s (Fin.castAdd (2*4) g) = false :=
    decide_eq_false (not_not.mpr g.isLt)
  have systematic := RS.binary_systematic (n:=checks s) (t:=4)
    (degree s r) (header_room s ok) (padded s r z)
  have value := congrFun (congrFun systematic g) k
  change symbols s ok z (Fin.castAdd (2*4) g) k = _ at value
  erw [low, value, padded] at p
  change (sites P n w (Scalar.index s g.val k.val)).narrow 2 =
    Upper.readBit (Desk.narrow (s:=s) (a:=P.slots n) z) (Scalar.index s g.val k.val) at p
  erw [ij,Upper.readBit,dite_eq_left i.isLt] at p
  exact p


end Ribbon
end
end Gacs.Paper.Frontier

