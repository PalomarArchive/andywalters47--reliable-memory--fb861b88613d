module

public import Gacs.Paper.Frontier.CallerContent

/-! §19.5. Feed the actual mathematical reader arbitrary Process inputs.
Only the address range through Rand contributes, with exact right padding.
Malformed and vacant words are interpreted by the same installed decoder. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Live.Parity Parity.Height RS
set_option maxRecDepth 3600
namespace Field
variable {r : ℕ}
def front (s : Level) (f : ℕ → Bool) : LetterRead.HeadWord s (Ribbon.Solo s) :=
  fun i => f i.val

def signal (s : Level) (r : ℕ) (f : ℕ → Bool) (g : Fin (checks s)) (k : Scalar.Bits s r) :=
  let i := Scalar.index s g.val k.val
  if i ≤ stem Access.fixed s then f i else false

theorem identity (s : Level) (r : ℕ) (f : ℕ → Bool) (room : Ribbon.Room s r) :
    Ribbon.front room (Ribbon.scalarWord s r (front s f)) = front s f := by
  funext i
  rw [Ribbon.front,Ribbon.scalarWord,Ribbon.point_pins]
  change Upper.readBit _ i.val = _
  rw [Upper.readBit,dite_eq_left i.isLt]

theorem lanes (s : Level) (ok : Scale s.plan r) (f : ℕ → Bool) :
    Stripes.split (Ribbon.scalarWord s r (front s f)) 0 = signal s r f := by
  funext g k
  rw [Stripes.split,Ribbon.scalarWord,Ribbon.pins,Stripes.stripe_bundle,Upper.readBit]
  have e : (finProdFinEquiv (g,k)).val = Scalar.index s g.val k.val := by
    change k.val + RS.width (degree s r) * g.val = _
    have a := congrArg (· * g.val) (Height.width s ok)
    rw [Nat.add_comm,show RS.width (degree s r)*g.val = 54*s.P*g.val from a]
    rfl
  have width : Binary.width s.next + (Ribbon.Solo s).utility = stem Access.fixed s := rfl
  by_cases c : Scalar.index s g.val k.val ≤ stem Access.fixed s
  · rw [dite_eq_left (by omega)]
    unfold front signal
    simp only [e,ite_eq_left c]
  rw [dite_eq_right (by omega)]
  exact (ite_eq_right c).symm

variable (ok : Scale P.plan r) (room : Ribbon.Room (P.lev n) r)
    (f : ℕ → Bool) (w : Block (P.floor n).S (P.lev n).Q)

def printed :=
  ∀ (g : Scalar.Symbols (P.lev n)) (k : Scalar.Bits (P.lev n) r),
    (Ribbon.sites P n w (Scalar.index (P.lev n) g.val k.val)).narrow
      (Slot.box Slot.util (Scalar.rail (P.lev n) g)) =
        encoded (P.lev n) ok (signal (P.lev n) r f) g k

theorem exactCode (h : printed ok f w) :
    let q := Ribbon.utilPacket P n ok
    q.read w = q.code.encode (Ribbon.scalarWord (P.lev n) r (front (P.lev n) f)) := by
  let s := P.lev n
  let z := Ribbon.scalarWord s r (front s f)
  let a := Header.read (checks s) (degree s r) (RS.width (degree s r))
    (Live.low Slot.util) (Live.high Slot.util) 0 (Ribbon.narrowRows (Ribbon.sites P n w))
  change a = Stripes.encode (degree s r) (Header.identity (checks s) 1) (header_room s ok) z
  funext g
  apply Stripes.equal
  intro j
  have one : j = 0 := Subsingleton.elim _ _
  rw [one]
  funext k
  rw [Stripes.encode,Stripes.parallel,Stripes.stripe_bundle]
  have eq : Stripes.split z 0 = signal s r f := lanes s ok f
  rw [eq]
  exact (Ribbon.readCell ok w g k).trans (h g k)

theorem decoded (h : printed ok f w) {w' : Block (P.floor n).S (P.lev n).Q}
    (hit : burst 21 2 w' w) :
    let tr := (Ribbon.wires P n ok room).reader.tracks
    Nineteen.accepted tr w' ∧ letter tr w' =
      LetterRead.raw (P.lev n) (P.slots n) (front (P.lev n) f) (WidthZero.empty _) := by
  have clean := exactCode ok f w h
  have b : Nineteen.close (Ribbon.utilPacket P n ok) w'
      (Ribbon.scalarWord (P.lev n) r (front (P.lev n) f)) := by
    have q := Ribbon.damaged_header ok hit
    rw [show _ = _ from clean] at q
    exact q
  refine ⟨(Ribbon.scalar_accepted ok room w').mpr (unpack_close _ b).2,?_⟩
  have e := letter_close (Ribbon.wires P n ok room).reader.tracks
    (g:=fun _ => Ribbon.emptyPacket (P.lev n) r) b (Ribbon.dummy ok w')
  rw [e,Ribbon.pack_eq]
  erw [identity _ _ _ room]

end Field

end
end Gacs.Paper.Frontier.Caller

