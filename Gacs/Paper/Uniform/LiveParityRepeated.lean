module

public import Gacs.Paper.Uniform.LiveParityDedicated
public import Gacs.Paper.Uniform.LiveWave

/-! §§13.3,19.1. On the clean wave a pulse is active
for 132 physical calls, not just one. A source untouched on its
own three ages therefore stays fixed through the receiving call,
including either sign of the real 65-call skew. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}

namespace Pulse
variable {N z src dst home : ℕ} {f : ℕ → Orders}

open Twelve Desk.Wave
variable {s : Level} {x : Trace}

abbrev active (s : Level) (i a t : ℕ) := count s i t = a+1

def fires (s : Level) (a : ℕ) (f : ℕ → Orders) (x : Trace) :=
  ∀ i < s.Q, ∀ t, date s i a ≤ t → t < date s i (a+3) →
    ∀ k, own k → x (t+1) i k =
      if active s i a t then actBit (source (x t) i) (x t i k) ((f i).action k)
      else x t i k

variable {a : ℕ} (p : fires s a f x)

theorem steady (u : ℕ) (l : u ≤ t) (h : ∀ r, u ≤ r → r < t → x (r+1) i k = x r i k) :
    x t i k = x u i k := by
  induction t, l using Nat.le_induction with
  | base => rfl
  | succ t q ih =>
    rw [h _ q (by omega)]
    exact ih (fun r v b => h _ v (by omega))

include p in
theorem spare (h : i < s.Q) (b : own k) (off : (f i).action k = .keep)
    (l : date s i a ≤ t) (e : t ≤ date s i (a+3)) :
    x t i k = x (date s i a) i k := by
  apply steady _ l
  intro r v u
  rw [p i h r v (by omega) k b,off,actBit,ite_self]

def snap (s : Level) (a : ℕ) (x : Trace) : Plane :=
  fun i k => if k < 60 ∨ 80 ≤ k ∧ k < 128 then x (date s i a) i k else false

theorem read (s : Level) (b : own k) (a : ℕ) :
    snap s a x i k = x (date s i a) i k := ite_eq_left b

theorem addresses (r : Ref) : source (x t) i r = x t (cell i r) r.2 := by
  rcases r with ⟨j,k⟩
  cases j with
  | none => rfl
  | some j => cases j <;> rfl

theorem near_cell (r : Ref) : (i : ℤ)-1 ≤ cell i r ∧ (cell i r : ℤ) ≤ (i : ℤ)+1 := by
  rcases r with ⟨j,k⟩
  cases j with
  | none => simp only [cell];omega
  | some j => cases j <;> simp only [cell] <;> omega

include p in
theorem constant (live : active s i a t) (r : Ref) (b : stable s.Q i f r) :
    source (x t) i r = source (snap s a x) i r := by
  have q := Desk.Wave.near s i (near_cell (i:=i) r)
  have e : source (snap s a x) i r = snap s a x (cell i r) r.2 := by
    rcases r with ⟨j,k⟩
    cases j with
    | none => rfl
    | some j => cases j <;> rfl
  rw [e,read _ b.1,addresses]
  unfold active count at live
  exact spare p b.2.2.1 b.1 b.2.2.2 (by unfold date;omega) (by unfold date;omega)


end Pulse

end
end Gacs.Paper.Uniform.Live.Parity

