module

public import Gacs.Paper.Uniform.LiveRecoverTape

/-! §19.1. Measure the eight actual checks, reserving them during all trials. Each check uses every received bit, including the parity positions the final report will omit. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Tree
open Gacs.Strong (Word)
open Twelve RS Parity
variable {d n t k m i j : ℕ}
set_option synthInstance.maxSize 1024

namespace Tape
variable {x : Trace} {a b c : Register}
def observeAt (b : Register) (j : ℕ) (a : Register) : Tape :=
  .join (.localOp pending (factor b j)) (.collect a)

theorem observeOff (s : Saved c) (q : c ≠ a) :
    off c (observeAt b j a) := ⟨s.2,q⟩

theorem observes (h : Executes d n x t (observeAt b j a)) (u : j < 8)
    (clean : External a.val) (g : Fin n) :
    slot d n x (atEnd d n t (observeAt b j a)) a g = Wire.scan (slot d n x t b) j := by
  rw [observeAt,afterJoin,atEnd,priceCollect]
  obtain ⟨first,last⟩ := h.both
  apply last.travel.moment clean _ g
  intro i
  rw [first.applied (by have := (factorBill b u).2;omega),factor_eq]
  rfl

def measure : ℕ → Tape
  | 0 => .empty
  | j+1 => .join (measure j) (observeAt received j (moment j))

theorem measureOff (s : Saved c) (q : ∀ j < k, c ≠ moment j) : off c (measure k) := by
  induction k with
  | zero => trivial
  | succ j ih =>
    exact ⟨ih (fun _ h => q _ (by omega)),observeOff s (q _ (by omega))⟩

theorem receivedOff (k : ℕ) : off received (measure k) := by
  apply measureOff memReceived
  intro j _ q
  have f : 97 = 99+j%8 := congrArg Subtype.val q
  omega

theorem measured (p : Executes d n x t (measure k)) (h : k ≤ 8) (i : Fin n) (a : j < k) :
    slot d n x (atEnd d n t (measure k)) (moment j) i =
      Wire.scan (slot d n x t received) j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [measure,afterJoin]
    obtain ⟨first,last⟩ := p.both
    by_cases e : j = k
    · subst j
      rw [observes last (by omega) (savedMoment _).1 i,first.frozen memReceived (receivedOff _)]
    have q : moment j ≠ moment k := by
      intro e
      have f : 99+j%8 = 99+k%8 := congrArg Subtype.val e
      rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at f
      omega
    rw [last.frozen (savedMoment _) (observeOff (savedMoment _) q),ih first (by omega) (by omega)]

def Status (d n : ℕ) (x : Trace) (t : ℕ) (y : Fin n → Wire.Row d) :=
  slot d n x t received = y ∧
  ∀ i : Fin n, Reports (localBank d x t i.val) (Wire.measurements 4 y)

theorem initial (p : Executes d n x t (measure 8)) :
    Status d n x (atEnd d n t (measure 8)) (slot d n x t received) := by
  refine ⟨p.frozen memReceived (receivedOff _),fun i j h => ?_⟩
  rw [Wire.measured _ _ h]
  exact measured p le_rfl i h

end Tape

end Gacs.Paper.Uniform.Live.Recover.Tree

