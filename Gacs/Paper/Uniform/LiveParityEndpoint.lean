module

public import Gacs.Paper.Uniform.LiveParityPassage

/-! §19.3 → §19.5. Read the genuine physical payload
banks at the two ends of a scheduled pair. Under the gate
equations, the high and low readbacks together are exactly the
full product code applied to the initial information. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}

namespace Pulse
variable {N z src dst home : ℕ} {f : ℕ → Orders}

open Twelve Desk.Wave
open Parity.Layout
variable {s : Level} {c start len : ℕ} {X : Pass c}
variable {a : Spread} (b : a.Allowed d)
    (o : ∀ y, Paid s (a.table y) a.lo len) (q : Windows s a start len X)
include b o q

theorem inWord :
    dataWord d (dual s X start len a.period) a.A a.H 0 a.src b.long =
      dataWord d (atAge s X) a.A a.H start a.src b.long := by
  funext y
  apply Stripes.equal
  intro h
  rw [dataWord,dataWord,Stripes.stripe_bundle,Stripes.stripe_bundle]
  funext k
  exact starting o q (data_inside b.pair (Stripes.dimension h).2.1.isLt (Fin.isLt _)
    b.long b.size (datum b.long h y) (k.isLt.trans_eq b.width) b.actual) (o false).src _

def packet (a : Spread) (d : ℕ) (Y : Pass c) (t : ℕ) :=
  Stripes.payload a.P a.H a.n d (a.bank Y t)

theorem outWord :
    packet a d (atAge s X) (start+len+len) =
      a.output d (dual s X start len a.period) 0 := by
  funext g
  apply Stripes.equal
  intro h
  rw [packet,Spread.output,Stripes.payload,Stripes.payload,Stripes.stripe_bundle,Stripes.stripe_bundle]
  funext k
  have l := (Stripes.dimension h).2.1.isLt
  have e := k.isLt.trans_eq b.width
  have fit : Stripes.first a.P (g.val+1) ≤ a.H := by
    rw [b.size,← Stripes.total a.P a.n b.long]
    exact Stripes.monotone b.pair g.isLt
  unfold Stripes.symbol Stripes.contact
  dsimp only
  split
  · apply ending o q _ (o false).dst _
    have v := Stripes.check_place b.pair g.val e
    have z := (Stripes.within v.1 v.2 fit (!side h)).1
    have k2 := Nat.mul_le_mul_right (2*a.H) b.pair
    have enough := b.actual
    unfold side at z
    dsimp only
    cases decide (k.val%2=1) <;> simp only [Bool.toNat_false,Bool.toNat_true,
      Nat.mul_zero,Nat.mul_one] <;> omega
  next h' =>
    exact ending o q (data_inside b.pair l g.isLt b.long b.size h' e b.actual)
      (o false).low _

theorem paid_payload :
    packet a d (atAge s X) (start+len+len) =
      (Stripes.code d (Stripes.payloadPlace b.long c) b.room).encode
        (dataWord d (atAge s X) a.A a.H start a.src b.long) := by
  rw [outWord b o q,Spread.encoded b (passage o q),inWord b o q]


end Pulse

end
end Gacs.Paper.Uniform.Live.Parity

