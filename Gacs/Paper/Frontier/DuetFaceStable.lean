module

public import Gacs.Paper.Frontier.DuetArmOrderGoal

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

/-- At a surviving nonmember the last live switch was a continuation.
In particular a real channel cannot silently reset to an inner address. -/
theorem faceStable {P : Design} {δ : ℝ} (r : Stage P δ)
    (h : Locus.Holding r.A x v t) (last : (atCell r.A ⟨x,t⟩).kind ≠ .member) :
    (atCell r.A ⟨x,v⟩).kind = (atCell r.A ⟨x,t⟩).kind ∧
      (atCell r.A ⟨x,v⟩).addr = (atCell r.A ⟨x,t⟩).addr := by
  let q := fun i => (r.cell (h.letters i)).2
  have run (i : ℕ) (l : i ≤ h.n) (old : (q i).kind ≠ .member) :
      (q 0).kind = (q i).kind ∧ (q 0).core.val.addr = (q i).core.val.addr := by
    induction i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i ih =>
      have trace := h.move i l
      obtain ⟨_,_,call⟩ := r.side trace.1
      obtain ⟨_,eq⟩ := (call.survivor trace.2.1 trace.2.2).2.resolve_right (by
        rintro ⟨_,_,c⟩
        apply old
        exact call.kind.trans (by rw [c];rfl))
      have address := congrArg Head.addr (call.head trace.2.2.1)
      rw [eq] at address
      have keep : (q (i+1)).kind = (q i).kind := call.kind.trans (by rw [eq];rfl)
      have raw : (q (i+1)).core.val.addr = (q i).core.val.addr := address
      obtain ⟨left,right⟩ := ih (by omega) (fun m => old (keep.trans m))
      exact ⟨left.trans keep.symm,right.trans raw.symm⟩
  unfold atCell at last ⊢
  rw [←h.first,←h.last]
  apply run h.n le_rfl
  unfold q
  rw [h.last]
  exact last

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

