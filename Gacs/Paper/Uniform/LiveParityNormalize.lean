module

public import Gacs.Paper.Uniform.LiveParityReduce

/-! §§19.1,19.3. A pair of opposite scans maps any requested
source to its new pitch. The receiving column decides by comparing
addresses. No source outside the caller's input is assumed. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


abbrev MapAt := ℕ → ℕ

def pick (f : MapAt) (dir : Bool) : Choice := fun r i =>
  if (if dir then i+r=f i else f i+r=i ∧ 0 < r) then .take else .ignore

def normalize (N src : ℕ) (f : MapAt) : Job := fun r i =>
  if r < span N then sweep N src true (pick f true) r i
  else sweep N src false (pick f false) (r-span N) i

def scans (N : ℕ) := span N+span N

variable {x : Trace} {N src : ℕ} {f : MapAt}
    (p : Plays N x t (scans N) (normalize N src f))
include p

theorem front : Sweeps N src true (pick f true) x t := by
  have e := p.block (u:=0) (v:=span N) (g:=sweep N src true (pick f true))
    (by unfold scans;omega) (by
      intro r l;funext i;rw [zero_add,normalize,ite_eq_left l])
  rwa [Nat.add_zero] at e

theorem back : Sweeps N src false (pick f false) x (t+span N) := by
  apply p.block (u:=span N) (by unfold scans;exact le_rfl)
  intro r _
  funext i
  rw [normalize,ite_eq_right (by omega),Nat.add_sub_cancel_left]

def External (k : ℕ) := (k < carrier ∨ result < k) ∧ k < Slot.boxes

theorem private_slot (h : i < N) (e : External k) :
    x (t+scans N) i k = x t i k := by
  rw [scans,← Nat.add_assoc,spare (back p) h e.2 e.1,spare (front p) h e.2 e.1]

theorem normalized (h : i < N) (e : f i < N) (free : External src) :
    x (t+scans N) i result = x t (f i) src := by
  rw [scans,← Nat.add_assoc]
  by_cases q : i ≤ f i
  · rw [passed (back p) h (by intro z _;rw [pick,ite_eq_right (by simp;omega)])]
    rw [captured (front p) h (r:=f i-i) (by omega)
      (by rw [pick,ite_eq_left (by simp;omega)])
      (by intro z l _;rw [pick,ite_eq_right (by simp;omega)])]
    rw [enters (front p) (by omega),Nat.add_sub_of_le q]
  rw [captured (back p) h (r:=i-f i) (by omega)
    (by rw [pick,ite_eq_left (by simp;omega)])
    (by intro z l _;rw [pick,ite_eq_right (by simp;omega)])]
  rw [leaves (back p) h (by omega),Nat.sub_sub_self (by omega),
    spare (front p) e free.2 free.1]


end
end Gacs.Paper.Uniform.Live.Parity

