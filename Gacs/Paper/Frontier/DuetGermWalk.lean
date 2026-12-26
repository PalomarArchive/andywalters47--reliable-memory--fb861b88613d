module

public import Gacs.Paper.Frontier.DuetGermInward

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}
open Fifteen Seventeen
namespace Ridge
variable {x X O Y : ℤ} {D : Bool} {p q : Time}

variable {τ : ℕ → Time}

namespace Sprout
open Time19.Chase
variable {n : ℕ}

/-- A weak orientation allows the final read to be at the
centre itself. The next inward step rules that case out. -/
def faces (s : Level) (d : Bool) (r : ℤ) :=
  if d then r ≤ center s else center s ≤ r

theorem orient {s : Level} {d e : Bool} {r : Cell s} (l : faces s d r.addr.val)
    (h : Thirteen.outward r (!e)) : e = d ∧ faces s d (r.addr.val + sign e) := by
  cases d <;> cases e <;> simp [faces,Thirteen.outward,sign] at * <;> omega

/-- Real witnesses for the linked losses, in order towards the germ centre. -/
structure Walk (j : MachineStage g) (X : ℤ) (D : Bool) (w v : Time) (n : ℕ)
    (τ : ℕ → Time) : Prop where
  days : ∀ k ≤ n, τ k ∈ Set.Icc w v
  lag : ∀ k ≤ n, v ≤ τ k+267*k*j.s.high
  present : ∀ k ≤ n, Growing (g:=g) j ((ray j.s X D).place k) (τ k) (44-k)
  axis : faces j.s D (addrAt j.A ⟨(ray j.s X D).place n,τ n⟩)
  linked : ∀ k < n, τ (k+1) ≤ τ k ∧
    ∀ u ∈ Set.Icc (τ (k+1)) (τ k), (j.data ((ray j.s X D).place k) u).kind ≠ .member

theorem around (s : Level) (X : ℤ) (D : Bool) {n : ℕ} (l : n ≤ 43) :
    Near s X ((ray s X D).place n) 700 := by
  refine ⟨(n:ℤ)*sign D,?_,rfl⟩
  cases D <;> simp [sign] <;> omega

theorem more (j : MachineStage g) (X : ℤ) (D : Bool) (n : ℕ) :
    Gap15.near j.A ((ray j.s X D).place n) D = (ray j.s X D).place (n+1) := by
  change Ten.shift (X + ((n:ℤ)*sign D)*j.s.B) D j.s.B = X + (((n+1:ℕ):ℤ)*sign D)*j.s.B
  cases D <;> simp [Ten.shift,sign] <;> ring

end Sprout

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

