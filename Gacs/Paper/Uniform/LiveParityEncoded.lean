module

public import Gacs.Paper.Uniform.LiveParityBoth

/-! §§19.1–3 → §19.5. Read the actual low and high output banks.
The payload packet equals the full systematic codeword, including
the redundancy of the opposite halves, after the local gates. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


namespace Layout.Spread
open RS.Stripes (lanes)
variable {c : ℕ}

def bank (a : Spread) (X : Pass c) (t : ℕ) : Stripes.ArrayAt c := fun i b z =>
  match b with
  | .field l => X z t (a.A+a.P*i+l) a.lo
  | .redun r => X z t (a.A+(2*a.H)*r.toNat+i) a.dst

def output (a : Spread) (d : ℕ) (X : Pass c) (t : ℕ) :=
  Stripes.payload a.P a.H a.n d (a.bank X (a.stop t))

variable {a : Spread} {X : Pass c} (b : a.Allowed d) (p : a.Pair X t)
include b p

theorem systematic (h : Fin (lanes a.P c)) (y : Fin a.n) :
    Stripes.lane (Stripes.payloadPlace b.long c) (a.output d X t) h (Fin.castAdd 8 y) =
      Stripes.split (dataWord d X a.A a.H t a.src b.long) h y := by
  funext k
  rw [Stripes.lane,output,Stripes.payload,Stripes.stripe_bundle,
    Stripes.split,dataWord,Stripes.stripe_bundle]
  have q := datum b.long h y
  rw [Stripes.symbol]
  dsimp only
  dsimp only [key] at q
  rw [Stripes.contact,ite_eq_right q]
  exact passed b p _ (data_inside b.pair (Stripes.dimension h).2.1.isLt
    (Fin.isLt _) b.long b.size q (k.isLt.trans_eq b.width) b.actual)

theorem parity (h : Fin (lanes a.P c)) (z : Check) :
    let E := Stripes.payloadPlace b.long c
    Stripes.lane E (a.output d X t) h (Fin.natAdd a.n z) =
      Stripes.lane E ((Stripes.code d E b.room).encode
        (dataWord d X a.A a.H t a.src b.long)) h (Fin.natAdd a.n z) := by
  intro E
  funext q
  refine Eq.trans ?_ (both b p h z q)
  have l : key h < a.P := (Stripes.dimension h).2.1.isLt
  have g : 8*key h+8 ≤ a.n := by have := b.long;omega
  have place : (E h (Fin.natAdd a.n z)).val = 8*key h+z.val := Stripes.check_at g z
  have e : 8*key h ≤ 8*key h+z.val ∧ 8*key h+z.val < 8*key h+8 := by
    have h : z.val < 8 := z.isLt
    omega
  rw [Stripes.lane,output,Stripes.payload,Stripes.stripe_bundle,Stripes.symbol]
  dsimp only [key] at e place
  rw [Stripes.contact,place,ite_eq_left e]
  have er : (decide (q.val%2=1)).toNat = q.val%2 := by
    by_cases r : q.val%2=1
    · rw [r];rfl
    rw [show q.val%2=0 by omega];rfl
  simp only [bank,er]
  rfl

theorem encoded :
    a.output d X t =
      (Stripes.code d (Stripes.payloadPlace b.long c) b.room).encode
        (dataWord d X a.A a.H t a.src b.long) := by
  let E := Stripes.payloadPlace b.long c
  funext g
  apply Stripes.equal
  intro h
  obtain ⟨i,rfl⟩ := (E h).surjective g
  change Stripes.lane E _ h i = Stripes.lane E _ h i
  refine Fin.addCases (fun y => ?_) (fun z => parity b p h z) i
  exact (systematic b p h y).trans (congrFun
    (Stripes.systematic d E b.room (dataWord d X a.A a.H t a.src b.long) h) y).symm

end Layout.Spread


end
end Gacs.Paper.Uniform.Live.Parity

