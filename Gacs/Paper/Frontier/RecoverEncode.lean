module

public import Gacs.Paper.Frontier.RecoverReload

/-! §19.1 → Legalize. The existing physical scalar encoder, fed the normalized header and zero padding at its prepared pin, produces exactly the canonical re-readable stripe. The tail beyond the information field needs no premise. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Ribbon
open Gacs.Strong (Word)
open Twelve RS
noncomputable section
open scoped Classical
set_option synthInstance.maxSize 1024

open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
set_option maxRecDepth 3000
variable {s : Level} {r l t : ℕ} (ok : Scale s.plan r)
  (z : Upper.Raw s (Solo s)) (x : Parity.Trace)

def laidOut (s : Level) (z : Upper.Raw s (Solo s)) (x : Parity.Trace) (t : ℕ) :=
  ∀ i < checks s * (54*s.P), x t i Header.prepared =
      Upper.readBit (Desk.narrow (s:=s) (a:=Solo s) z) i

include ok

theorem packedInfo (prepared : laidOut s z x t) :
    Parity.Header.raw (checks s) (degree s r) (54*s.P) t (fun _ : Fin 1 => x) =
      scalarInput s r z := by
  funext g
  apply Stripes.equal
  intro j
  funext k
  rw [Parity.Header.raw,scalarInput,scalarWord,pins,Stripes.stripe_bundle,Stripes.stripe_bundle]
  have h := prepared (54*s.P*g.val+k.val) (by
    have a := Nat.mul_le_mul_right (54*s.P) g.isLt
    have b : k.val < 54*s.P := k.isLt.trans_eq (Height.width s ok)
    rw [Nat.succ_mul,Nat.mul_comm g.val] at a
    omega)
  rw [h]
  change Upper.readBit _ (54*s.P*g.val+k.val) =
    Upper.readBit _ (k.val + RS.width (degree s r)*g.val)
  rw [← Height.width s ok,Nat.add_comm (RS.width (degree s r)*g.val)]

theorem asWord (i : Ink) :
    Recover.single (Header.read (checks s) (degree s r) (54*s.P)
      (Live.low l) (Live.high l) t (fun _ : Fin 1 => fun _ => i)) =
      wordAt (checks s) (degree s r) l i := by
  funext g k
  rw [Recover.single,Header.read,Stripes.stripe_bundle,wordAt]
  rw [← Height.width s ok]

theorem writeBack (safe : l < 40) (prepared : laidOut s z x t)
    (run : (Header.atLevel s l).Phase (Live.low l) x t) :
    wordAt (checks s) (degree s r) l (x (t+(Header.atLevel s l).duration)) = canonical ok z := by
  have h := Header.encoded (X:=fun _ : Fin 1 => x) (Header.payable s ok safe) (fun _ => run)
  rw [packedInfo ok z x prepared] at h
  refine Eq.trans ?_ ((congrArg Recover.single h).trans ?_)
  · exact (asWord (s:=s) (t:=t) (l:=l) ok _).symm
  exact Recover.encode (header_room s ok) (scalarInput s r z)

end
end Gacs.Paper.Frontier.Ribbon

