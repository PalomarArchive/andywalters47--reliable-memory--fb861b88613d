module

public import Gacs.Paper.Uniform.LiveCallerBasis
public import Gacs.Paper.Uniform.LiveScalarEntry

/-! §19.7. All three deterministic Compute ballots and the one random adjustment have a paid warm interval and a distinct pulse before Process. Their timing uses the caller’s actual age, without a lockstep assumption. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Caller
open Twelve Thirteen Seventeen Template Systematic
open scoped Classical Template.Eval Control
noncomputable section
variable {s : Level} {p : Access.Plan} {i : Ten.Input View}

open Parity Parity.Pulse Parity.Pulse.BusRun Twenty Live.Desk
open Last
namespace Ballots
variable {u j t r n : ℕ} {l : Option (Fin 3)}

def starts (s : Level) : Option (Fin 3) → ℕ
  | none => Draw.beginAge (Recover.Receiver.plan 305) s
  | some l => Scalar.moment s l

def target : Option (Fin 3) → ℕ
  | none => drawSlot
  | some l => Slot.vote l.val

def need (s : Level) (i n : ℕ) : Option (Fin 3) → Need
  | none => BusRun.head s .random .rand drawSlot i n
  | some l => BusRun.head s .result .cpt (Slot.vote l.val) i n

def pulseAt (s : Level) (l : Option (Fin 3)) := starts s l + 2*s.Q + 1

abbrev PaidFor (s : Level) := Draw.Budget (Recover.Receiver.plan 305) s

theorem paid (l : Option (Fin 3)) (e : PaidFor s) :
    s.compute ≤ starts s l ∧ starts s l + fee s + 2*s.Q ≤ s.process := by
  cases l with
  | some l => exact Scalar.time s l e
  | none =>
    have u := Draw.tailRoom e
    exact ⟨by simp only [starts,Draw.beginAge,Draw.pulse,Wave.origin];omega,
      u.trans (Wave.room s 2).1⟩

theorem times (l : Option (Fin 3)) (e : PaidFor s) :
    s.compute ≤ starts s l ∧ starts s l < pulseAt s l - 1 ∧
      pulseAt s l < starts s l + fee s ∧ pulseAt s l + 1 < s.process := by
  have := paid l e
  have h := (stages s).1
  simp only [pulseAt,Pulse.fee,Visit.code] at *
  omega

theorem window (j : ℕ) (l : Option (Fin 3)) (e : PaidFor s)
    (lo : starts s l ≤ n) (hi : n < starts s l + fee s) :
    ((⟨s,j,305⟩ : Visit).compute (clock s n)).pending = some (need s j (n - starts s l) l) := by
  have d := Wave.date_count s j n
  cases l with
  | some l =>
    have a := Scalar.window (t := Wave.date s j n) j l e (by rw [d];exact lo) (by rw [d];exact hi)
    rw [d] at a; exact a
  | none =>
    have a := Draw.remaining (t := Wave.date s j n) (i:=j) e (by rw [d];exact lo)
    dsimp only at a
    change n < Draw.endAge (Recover.Receiver.plan 305) s at hi
    rw [d,ite_eq_left hi] at a;exact a

end Ballots

end
end Gacs.Paper.Uniform.Live.Caller

