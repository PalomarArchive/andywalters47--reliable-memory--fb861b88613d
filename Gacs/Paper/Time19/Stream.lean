module

public import Gacs.Paper.Time19.FirstHit

/-! Select repeated calls at one site. Leave three entire dwell
times between successive reservations at that site. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Lift21
open scoped Classical Control
noncomputable section

def entry (A : ℕ → Prop) (fromDate : Time) (k : ℕ) (_ : Unit) :=
  fromDate ≤ k ∧ A k

inductive CallsAt (A : ℕ → Prop) (fromDate gap : Time) : ℕ → ℕ → Prop where
  | first {k} : FirstHit (entry A fromDate) k () → CallsAt A fromDate gap 0 k
  | later {i k l} : CallsAt A fromDate gap i k → FirstHit (entry A (k+gap)) l () → CallsAt A fromDate gap (i+1) l

namespace CallsAt
variable {A D : ℕ → Prop} {t gap : Time} {i j k l : ℕ}

theorem eligible (a : CallsAt A t gap i k) : t ≤ k ∧ A k := by
  induction a with
  | first h => exact h.now
  | later _ e ih => exact ⟨ih.1.trans (le_self_add.trans e.now.1),e.now.2⟩

theorem unique (a : CallsAt A t gap i k) (b : CallsAt A t gap i l) : k = l := by
  induction a generalizing l with
  | first h =>
    cases b with
    | first d => exact (h.unique d).1
  | later _ e ih =>
    cases b with
    | later f d => cases ih f; exact (e.unique d).1

theorem spacing (a : CallsAt A t gap i k) (b : CallsAt A t gap j l) (u : i < j) :
    (k:Time)+gap ≤ l := by
  induction b with
  | first _ => omega
  | @later q r s f d ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with e|e
    · subst q
      rw [a.unique f]
      exact d.now.1
    exact (ih e).trans (le_self_add.trans d.now.1)

theorem transfer (a : CallsAt A t gap i k) (eq : ∀ l ≤ k, A l ↔ D l) :
    CallsAt D t gap i k := by
  induction a with
  | first h => exact .first (h.transfer fun l e _ => and_congr_right' (eq l e))
  | @later q r s f d ih =>
    have le : r ≤ s := Nat.cast_le.mp (le_self_add.trans d.now.1)
    exact .later (ih fun _ h => eq _ (h.trans le))
      (d.transfer fun l e _ => and_congr_right' (eq l e))

end CallsAt
end
end Gacs.Paper.Frontier.Time19.Chase
