module

public import Gacs.Paper.Uniform.LiveBandChosen
public import Gacs.Paper.Uniform.LiveParityExtract

/-! §19.3 → §19.5. One actual payload symbol. Data are indexed by ordinal in the upper packet. A check lives on the opposite half in one of two bands and has a specific physical spread address. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Bands
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z r : ℕ} {y : Wave.Triple s}


open Strong (Word)
open RS

abbrev Body (u : Level) := Word (Fabric.width u.next)
abbrev Axis (u : Level) := Fin (Stripes.lanes u.P (Fabric.width u))
abbrev Group (u : Level) := Fin (Height.count u+8)
abbrev Digit (u : Level) (r : ℕ) := Fin (RS.width (Height.degree u r))

def put (s : Level) (ok : Height.Scale s.plan r) (w : Body s) :=
  Height.fromLow s ok fun i => if l : i < Fabric.span s then
    Fabric.read s w ⟨i,l⟩ else fun _ => false

def canonical (s : Level) (ok : Height.Scale s.plan r) (w : Body s) :=
  (Stripes.code (Height.degree s r) (Stripes.payloadPlace (Height.long s ok) (Fabric.width s))
    (Height.room s ok)).encode (put s ok w)

structure Label (s : Level) (r : ℕ) where
  g : Group s
  h : Axis s
  k : Digit s r
  tag : 8*Layout.key h ≤ g.val ∧ g.val < 8*Layout.key h+8

namespace Label
variable (e : Label s r)

def branch : Bool := decide (e.k.val%2=1)
def col := Stripes.half (Height.half s) (!Layout.side e.h) (Stripes.check s.P e.g.val e.k.val)
def addr (A : ℕ) := A + Live.columns s * e.branch.toNat + e.col
def bit := Layout.base e.h
def value (ok : Height.Scale s.plan r) (w : Body s) :=
  Stripes.stripe (canonical s ok w e.g) e.h e.k

theorem legal (ok : Height.Scale s.plan r) : e.col < Live.columns s := by
  rw [Height.twice s ok]
  have l : 2 ≤ s.P := (by decide : 2 ≤ 9).trans (Height.few s)
  have b := Stripes.check_place l e.g.val (e.k.isLt.trans_eq (Height.width s ok))
  have fit : Stripes.first s.P (e.g.val+1) ≤ Height.half s := by
    rw [Height.length s ok,← Stripes.total s.P (Height.count s) (Height.long s ok)]
    exact Stripes.monotone l e.g.isLt
  exact (Stripes.within b.1 b.2 fit (!Layout.side e.h)).1

theorem inside (ok : Height.Scale s.plan r) (f : Repair.enough s a) :
    Wave.inside s (e.addr a) := by
  have c := e.legal ok
  have h := high_room s
  have g := Bool.toNat_le e.branch
  have t := Nat.mul_le_mul_left (Live.columns s) g
  unfold addr;unfold Repair.enough at f
  constructor <;> omega

theorem payload (V : Stripes.ArrayAt (Fabric.width s)) :
    Stripes.stripe (Stripes.payload s.P (Height.half s) (Height.count s) (Height.degree s r)
      V e.g) e.h e.k = V e.col (.redun e.branch) e.bit := by
  rw [Stripes.payload,Stripes.stripe_bundle]
  unfold Stripes.symbol
  dsimp only
  have g := e.tag
  unfold Layout.key at g
  rw [Stripes.contact,ite_eq_left g]
  rfl

end Label


end
end Gacs.Paper.Uniform.Live.Parity.Bands

