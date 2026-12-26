module

public import Gacs.Paper.Frontier.CallerColumn

/-! §19.5. The two 21-site scars constrain only the header coordinates the installed packet reader actually samples. All other registers, including the other rail at that site, may vary freely. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}


set_option maxRecDepth 3200
open Live.Parity Parity.Height RS
variable {r : ℕ} (ok : Scale P.plan r)
    (w : Block (P.floor n).S (P.lev n).Q) (z : (P.floor (n+1)).S)

def offset (s : Level) (g : Scalar.Symbols s) (k : Scalar.Bits s r) :=
  Scalar.index s g.val k.val

def Hits (base : Fin 2 → ℕ) (i : ℕ) := ∃ j, base j ≤ i ∧ i < base j+21

def Covered : Prop :=
  ∃ base : Fin 2 → ℕ, ∀ (g : Scalar.Symbols (P.lev n)) (k : Scalar.Bits (P.lev n) r),
    ¬Hits base (offset (P.lev n) g k) →
    (Ribbon.sites P n w (offset (P.lev n) g k)).narrow
      (Slot.box Slot.util (Scalar.rail (P.lev n) g)) = Ribbon.symbols (P.lev n) ok z g k

theorem close (h : Covered ok w z) :
    Nineteen.close (Ribbon.utilPacket P n ok) w (Ribbon.scalarInput (P.lev n) r z) := by
  obtain ⟨base,eq⟩ := h
  let s := P.lev n
  let a := Header.read (checks s) (degree s r) (RS.width (degree s r))
    (Live.low Slot.util) (Live.high Slot.util) 0 (Ribbon.narrowRows (Ribbon.sites P n w))
  let b := Ribbon.scalarInput s r z
  change burst 2 2 a (Stripes.encode (degree s r) (Header.identity (checks s) 1) (header_room s ok) b)
  refine ⟨fun j => base j/(54*s.P),fun g diff => ?_⟩
  by_contra miss
  apply diff
  apply Stripes.equal
  intro j
  have one : j = 0 := Subsingleton.elim _ _
  rw [one]
  funext k
  rw [Stripes.encode,Stripes.parallel,Stripes.stripe_bundle]
  have e := Ribbon.labels (s:=s) ok z
  change Stripes.split b 0 = _ at e
  rw [e]
  apply (Ribbon.readCell ok w g k).trans
  apply eq
  rintro ⟨i,lo,hi⟩
  have enough : 21 ≤ 54*s.P := by have := Height.few s; omega
  have fit : k.val < 54*s.P := by rw [←Height.width s ok]; exact k.isLt
  exact miss ⟨i,Ribbon.one_pair enough fit lo hi⟩

theorem read (room : Ribbon.Room (P.lev n) r) (h : Covered ok w z)
    (good : z.2.1.kind = .vac → z = Upper.vacancy (P.lev n).next (Upper.aux (P.lev n) (P.slots n))) :
    let t := (Ribbon.wires P n ok room).reader.tracks
    Nineteen.accepted t w ∧ letter t w = z := by
  have q := close ok w z h
  exact ⟨(Ribbon.scalar_accepted ok room w).mpr (unpack_close _ q).2,
    (letter_close (Ribbon.wires P n ok room).reader.tracks (g:=fun _ => Ribbon.emptyPacket (P.lev n) r) q (Ribbon.dummy ok w)).trans
      (Ribbon.roundTrip ok room z good)⟩


end
end Gacs.Paper.Frontier.Caller

