module

public import Gacs.Paper.Frontier.DuetStampedEdge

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

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}

theorem seatShift {s : Level} {z : ℤ} {k : ℕ} {X : Cell s}
    (home : Twelve.colony (Nineteen.place s z k) X.toHead = z)
    (raw : Twelve.legal X.toHead) (born : X.kind = .growth D) :
    X.addr.val = (k:ℤ)+sign D*s.Q := by
  have spot : Twelve.index X.toHead = (k:ℤ) := by
    apply mul_right_cancel₀ (show (s.B:ℤ) ≠ 0 from by exact_mod_cast (limits s).2.1.ne')
    unfold Twelve.colony Nineteen.place at home
    omega
  have rules : usual s X.addr ∧ Twelve.arm s D X.addr := by
    simpa [Twelve.legal,born] using raw
  unfold Twelve.index at spot
  change X.addr.val % (s.Q:ℤ) = (k:ℤ) at spot
  have r : 0 ≤ X.addr.val - sign D*s.Q ∧ X.addr.val - sign D*s.Q < s.Q := by
    unfold usual Twelve.arm at rules
    cases D <;> simp [sign] at * <;> omega
  have hit := Int.emod_eq_of_lt r.1 r.2
  rw [Int.sub_mul_emod_self_right,spot] at hit
  omega

theorem wingKind {s : Level} {k : ℕ} {X : Cell s} (on : k < s.Q)
    (raw : Twelve.legal X.toHead) (grown : X.kind.live)
    (off : X.kind ≠ .member) (nongerm : X.kind ≠ .germ)
    (seat : X.addr.val = (k:ℤ)+sign D*s.Q) :
    (X.kind = .growth D ∨ X.kind = .channel D) ∧
      (Twelve.endAddr s D = k → X.kind = .growth D) := by
  have law : Twelve.legal X.toHead := raw
  unfold Twelve.legal at law
  cases h : X.kind with
  | vac => exact (grown.1 h).elim
  | latent => exact (grown.2 h).elim
  | member => exact (off h).elim
  | germ => exact (nongerm h).elim
  | channel d | growth d =>
    cases D <;> cases d <;>
      simp [Twelve.endAddr,Twelve.arm,usual,h,sign] at law seat ⊢ <;> omega

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

