module

public import Gacs.Paper.Frontier.DuetWatchSpan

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

variable {p₀ : ℕ}


/-- Three local exposures that can actually erase or overwrite a utility
digit. A pitch may die and may receive another grant. No condition on
survival, bit values, or successful computation is used. -/
def Exposure (j : Stage a.design δ) (o x : ℤ) (q t : Time) : Prop :=
  let c := j.data x q
  (c.kind = .latent ∧ (j.data x t).kind = .vac) ∨
  (c.kind = .member ∧ Twelve.origin x c.core.val.toHead ≠ o ∧
    j.s.compute ≤ posAge j x q) ∨
  (c.kind = .germ ∧ innerAddr j.s c.core.val.addr.val ∧
    j.s.process ≤ posAge j x q ∧
    posAge j x q < j.s.process + Start.LiftSlot.elapsed ⟨j.s,c.core.val.addr.val,305⟩ ∧
    Start.LiftSlot.finalCall ⟨j.s,c.core.val.addr.val,305⟩ (posAge j x q-j.s.process))

def Sheltered (j : Stage a.design δ) (o x : ℤ) (w h : Time) :=
  ∀ t ∈ Set.Ioc w h, switch j.h x t → ∀ q, PhysicalRead j.A x q t →
    q+j.s.low/4 ≤ t → ¬ Exposure (a:=a) j o x q t

/-- An unexposed *single sampled pitch* retains its utility rails up
to the read, even when the surrounding colony has deaths and rebirths. -/
def RetentionGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {d : Bool} {u w h : Time} {i : ℕ},
    Studio j o u w d → 0 < i → i+1 < j.s.Q → w ≤ h → h ≤ w+reachSpan j.s →
    Watch (a:=a) j o i w h → Sheltered (a:=a) j o (pitch j o i) w h →
    ∀ b, (Caller.bank a.frame j.n (j.h (pitch j o i) h)).narrow (Slot.box Slot.util b) =
      (Caller.bank a.frame j.n (j.h (pitch j o i) w)).narrow (Slot.box Slot.util b)

end
end Gacs.Paper.Frontier.Cradle.Glass

