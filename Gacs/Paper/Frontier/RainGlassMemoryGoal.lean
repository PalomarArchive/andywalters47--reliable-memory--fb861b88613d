module

public import Gacs.Paper.Frontier.RainGlassResidual

/-! Allow real intervening deaths to latent and fresh grants. The certificate depends on the physical read, without assuming either surviving identity or stored program bits. -/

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
def Settled (m : Control.D s) :=
  m.kind = .latent ∨ (m.kind ≠ .member ∧
    (m.core.val.age.val < s.process ∨ Rain.base s + 8000*s.Q ≤ m.core.val.age.val)) ∨
    (m.kind = .member ∧ m.core.val.age.val < s.compute)

def Stored (j : Stage a.design δ) (x : ℤ) (w h : Time) :=
  w ≤ h ∧ (∀ y ∈ Set.Icc w h, (j.data x y).kind ≠ .vac) ∧
  ∀ v ∈ Set.Ioc w h, switch j.h x v → viewed j.A x v ∧
    ∀ q, PhysicalRead j.A x q v → Settled (j.data x q)

def SavedGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {x : ℤ} {w h : Time},
    Stored (a:=a) j x w h →
    ∀ d, (Caller.bank a.frame j.n (j.h x h)).narrow (Slot.box Slot.util d) =
      (Caller.bank a.frame j.n (j.h x w)).narrow (Slot.box Slot.util d)

def MemoryRoad (j : Stage a.design δ) (o : ℤ) (w h : Time) :=
  ∃ bad : Fin 2 → ℕ, ∀ i < j.s.Q, (∀ k, i < bad k ∨ bad k+21 ≤ i) →
    Stored (a:=a) j (pitch j o i) w h

def DormantGoal : Prop :=
  ∀ g (j : MachineStage g) {o : ℤ} {d : Bool} {u w h : Time},
    let a := Ribbon.receiver305 g
    Studio j o u w d → Two (a:=a) j o u w → MemoryRoad (a:=a) j o w h →
      signedAt g j o h (inkAt j o w)
end
end Gacs.Paper.Frontier.Cradle.Glass

