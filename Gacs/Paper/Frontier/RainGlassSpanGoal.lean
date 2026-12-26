module

public import Gacs.Paper.Frontier.RainGlassRetain
public import Gacs.Paper.Frontier.CradleRead

/-! §19.5 capture from the actual physical print. A switch in the final interval can invalidate the rails only after a loss, strike, or a member clock wrapping backwards. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}
open Splice
variable {b : Bool} {u v₀ w : Time} {r : ℕ}
open Ribbon RS
variable {l : Fin 3} {z : ℕ}
open Gap15 Seventeen.Locus
variable {h : Time}

def Span (j : Stage a.design δ) (x : ℤ) (w h : Time) : Prop :=
  w ≤ h ∧ (∀ v ∈ Set.Icc w h, (j.data x v).kind.live) ∧
    (∀ v ∈ Set.Ioc w h, viewed j.A x v) ∧
    ∀ t ∈ Set.Icc w h, (j.data x t).kind = .member → posAge j x t < j.s.compute

def RelayGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {x : ℤ} {w h : Time},
    Span (a:=a) j x w h → (j.data x w).kind ≠ .member →
    Rain.base j.s + 8000*j.s.Q ≤ posAge j x w →
    ∀ d, (Caller.bank a.frame j.n (j.h x h)).narrow (Slot.box Slot.util d) =
      (Caller.bank a.frame j.n (j.h x w)).narrow (Slot.box Slot.util d)

def DatedGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    Studio j o u v₀ b → Two (a:=a) j o u v₀ →
    ∀ (f : Scalar.Symbols j.s) (k : Scalar.Bits j.s a.degree),
    let i := Scalar.index j.s f.val k.val
    tapeAt (a:=a) j o i v₀ (Slot.box Slot.util (Scalar.rail j.s f)) =
      Ribbon.symbols j.s a.scale (asleep j.s (inkAt j o v₀)) f k

/-- Explicit physical exceptions at the point of use. -/
def Road (j : Stage a.design δ) (o : ℤ) (v₀ h : Time) :=
  ∃ bad : Fin 2 → ℕ, ∀ i < j.s.Q, (∀ k, i < bad k ∨ bad k+21 ≤ i) →
    Span (a:=a) j (pitch j o i) v₀ h

def SignedGoal : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) {o : ℤ} {b : Bool} {u v₀ h : Time},
    let a := Ribbon.receiver305 g
    Studio j o u v₀ b → Two (a:=a) j o u v₀ → Road (a:=a) j o v₀ h → signedAt g j o h (inkAt j o v₀)

end
end Gacs.Paper.Frontier.Cradle.Glass

