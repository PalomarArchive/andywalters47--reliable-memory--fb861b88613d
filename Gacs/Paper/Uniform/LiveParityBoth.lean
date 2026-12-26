module

public import Gacs.Paper.Uniform.LiveParityPhase

/-! §19.3. The two paid payload halves share one input and
operate on disjoint output ribbons. Source and output are
initially arbitrary. The two passes may reuse all work storage. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


namespace Layout
open RS.Stripes (lanes)
variable {c : ℕ}

structure Spread where
  N : ℕ
  P : ℕ
  n : ℕ
  A : ℕ
  H : ℕ
  src : ℕ
  dst : ℕ
  lo : ℕ

namespace Spread
variable (a : Spread)
def table (s : Bool) := pl a.N a.P a.n a.A a.H a.src a.dst s
def period := (a.table false).duration
def date (t : ℕ) (s : Bool) := if s then t+a.period else t
def stop (t : ℕ) := t+a.period+a.period

structure Allowed (d : ℕ) extends Enough d a.N a.P a.n a.A a.H a.src a.dst where
  output : Shape.Safe a.lo
  fresh : a.lo ≠ a.src
  high : a.lo ≠ a.dst

def Pair (X : Pass c) (t : ℕ) :=
  ∀ (s : Bool) (j : Fin c), (a.table s).Phase a.lo (X j) (a.date t s)

variable {a} {X : Pass c} (b : a.Allowed d)
include b
theorem slots (s : Bool) : (a.table s).Slots a.lo :=
  ⟨b.free,b.safe,b.apart,b.output,b.fresh,b.high⟩

variable (p : a.Pair X t)
include p

theorem across (s : Bool) (j : Fin c) (v : i < a.N) :
    X j (a.date t s+1) i a.src = X j t i a.src := by
  refine ((p s j).old (slots b s) v).trans ?_
  cases s
  · rfl
  exact (p false j).kept (slots b false) v

theorem passed (j : Fin c) (v : i < a.N) :
    X j (a.stop t) i a.lo = X j t i a.src :=
  ((p true j).sent (slots b true) v).trans ((p false j).kept (slots b false) v)

theorem history (s : Bool) :
    dataWord d X a.A a.H (a.date t s+1) a.src b.long =
      dataWord d X a.A a.H t a.src b.long := by
  funext y
  apply Stripes.equal
  intro h
  rw [dataWord,dataWord,Stripes.stripe_bundle,Stripes.stripe_bundle]
  funext k
  exact across b p s _ (data_inside b.pair (Stripes.dimension h).2.1.isLt
    (Fin.isLt _) b.long b.size (datum b.long h y) (k.isLt.trans_eq b.width) b.actual)

theorem both (h : Fin (lanes a.P c)) (z : Check) (q : Fin (RS.width d)) :
    let i := checkAt a.P a.A a.H (side h) (key h) z q
    let E := Stripes.payloadPlace b.long c
    X (base h) (a.stop t) i a.dst = Stripes.lane E
      ((Stripes.code d E b.room).encode (dataWord d X a.A a.H t a.src b.long))
      h (Fin.natAdd a.n z) q := by
  have w := written b.toEnough h z q (p (side h) (base h)).rest
  rw [history b p] at w
  refine Eq.trans ?_ w
  have l : key h < a.P := (Stripes.dimension h).2.1.isLt
  rw [Nat.add_assoc]
  cases side h
  · obtain ⟨fit,_,_,away⟩ := directed b.pair l z.isLt b.long b.size
      (q.isLt.trans_eq b.width) b.actual false
    exact (p true (base h)).unused (slots b true) fit away.ge
  rfl

end Spread
end Layout


end
end Gacs.Paper.Uniform.Live.Parity

