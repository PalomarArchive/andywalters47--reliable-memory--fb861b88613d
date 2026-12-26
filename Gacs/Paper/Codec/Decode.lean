module

public import Gacs.Paper.Codec.Locate

/-! Concrete §19.1 decoding on bits. Only the old word, the public sizes and the printed evaluation points enter this computation. -/

@[expose] public section

namespace Gacs.Paper.RS.Wire
open Gacs.Strong (Word)
open Polynomial
variable {d : ℕ}

variable {N n t : ℕ}

/-- Exactly the 2t checks. No out-of-range syndrome is read. -/
def measurements (t : ℕ) (y : Fin N → Row d) : ℕ → Row d :=
  let a := table (fun i : Fin (2*t) => scan y i.val)
  fun u => if h : u < 2*t then a ⟨u,h⟩ else blank d

def clear (t : ℕ) (y : Fin N → Row d) : Bool :=
  (List.range (2*t)).all (fun i => empty (scan y i))

def first (t : ℕ) (y : Fin N → Row d) (u : ℕ → Row d) : List ℕ → Fin N → Row d
  | [] => y
  | r::rs =>
    let a := trial r u y
    if clear t a then a else first t y u rs

def correct (t : ℕ) (y : Fin N → Row d) :=
  first t y (measurements t y) (List.range (t+1))

def decode (y : Fin (n+2*t) → Row d) : Fin n → Row d :=
  let a := correct t y
  fun i => a (i.castAdd (2*t))

noncomputable section

theorem measured (y : Fin N → Row d) (j : ℕ) (h : j < 2*t) :
    measurements t y j = scan y j := by
  simp [measurements,h]

theorem clear_exact (room : N+1 ≤ 2^width d) (y : Fin N → Row d) :
    clear t y = true ↔ valid (binaryPoints d room) t (value ∘ y) := by
  simp only [clear,List.all_eq_true,List.mem_range,empty_iff,valid,← scan_exact room y,
    Function.comp_apply]

theorem first_exact (room : N+1 ≤ 2^width d) (y : Fin N → Row d)
    (rs : List ℕ) (small : ∀ r ∈ rs, r ≤ t)
    (covers : ∀ r ∈ cleanTrials (binaryPoints d room) (value ∘ y) t, r ∈ rs) :
    value ∘ first t y (measurements t y) rs = repair (binaryPoints d room) (value ∘ y) t := by
  classical
  induction rs with
  | nil =>
    have z : ¬(cleanTrials (binaryPoints d room) (value ∘ y) t).Nonempty :=
      fun ⟨r,e⟩ => List.not_mem_nil (covers r e)
    rw [← distributed_exact,distributed,dite_eq_right z,first]
  | cons r rs ih =>
    have k := small r List.mem_cons_self
    have eq := trial_exact room _ y (measured y) k
    simp only [first]
    split
    next ok =>
      have g := (clear_exact room _).mp ok
      rw [eq] at g ⊢
      exact (repair_correct g (le_trans (sweep_bound _ _ _) k)).symm
    next bad =>
      apply ih (fun i a => small i (List.mem_cons_of_mem _ a))
      intro i h
      rcases List.mem_cons.mp (covers i h) with a|a
      · subst i
        apply (bad ?_).elim
        rw [clear_exact room,eq]
        exact fun j l => (Finset.mem_filter.mp h).2 ⟨j,l⟩
      exact a

/-- The executable first-success calculation agrees with Gács's
decoder at every coordinate and for every possible old row. -/
theorem correct_exact (room : N+1 ≤ 2^width d) (t : ℕ) (y : Fin N → Row d) :
    value ∘ correct t y = repair (binaryPoints d room) (value ∘ y) t :=
  first_exact room y _ (fun _ h => Nat.le_of_lt_succ (List.mem_range.mp h))
    (fun _ h => List.mem_range.mpr (Finset.mem_range.mp (Finset.mem_filter.mp h).1))

theorem decode_exact (room : n+2*t+1 ≤ 2^width d) (y : Fin (n+2*t) → Row d) :
    decode y = (binaryCode d room).decode y := by
  funext i
  apply injective d
  change value (correct t y (i.castAdd (2*t))) = (bits d).symm
    (bits d (repair (binaryPoints d room) (value ∘ y) t (i.castAdd (2*t))))
  rw [Equiv.symm_apply_apply]
  exact congrFun (correct_exact room t y) (i.castAdd (2*t))

/-- Closed, executable end-to-end correction of all permitted
symbol errors. There is no distribution assumption on the errors. -/
theorem recovers (room : n+2*t+1 ≤ 2^width d) (z : Fin n → Row d)
    (y : Fin (n+2*t) → Row d) (near : apart t y (encode t z)) : decode y = z := by
  rw [decode_exact room]
  rw [encode_exact room] at near
  exact binary_corrects d room z y near

end

end Gacs.Paper.RS.Wire
