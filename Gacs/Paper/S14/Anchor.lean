module

public import Gacs.Paper.S14.Early

/-! The unrestricted 2Δ sentence on p.143. Project
one synchronous step to the fields of Watch-depth,
Freeze and Heal-sync, on a window before the first
fresh March or Die call is due. Other field writes
are not included in this projection. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable (s : Level)

structure SyncView (s : Level) where
  cell : Cell s
  depth : Bool → Depth
  clear : Counter coolTime
  deriving Fintype

def undamaged (i : ℤ) : Cell s :=
  {tile (early s (decide (i < 0))) 0 i with frozen := blank}

def oneAge (i : ℤ) : SyncView s :=
  ⟨{undamaged s i with age := early s (decide (i ≤ 0))},
   fun j => count (if j then (s.Q - (residueAt s i).toNat)
     else (residueAt s i).toNat+1),loaded coolTime⟩

/-- Only the member at address zero of the
test colony has its age changed, from zero to one.
The measured depth on its outer side is one. -/
theorem end_hit :
    (∀ i, i ≠ 0 → (oneAge s i).cell = undamaged s i) ∧
    (oneAge s 0).cell = {undamaged s 0 with age := early s true} ∧
    (undamaged s 0).age.val = 0 ∧ ((oneAge s 0).depth false).val = 1 := by
  refine ⟨?_,rfl,rfl,?_⟩
  · intro i h
    have e : i ≤ 0 ↔ i < 0 := by omega
    simp only [oneAge,e]
    rfl
  · simp [oneAge,residueAt,count,healSpan,delta]

variable {s}

def cleanObserve (v : ℤ → SyncView s) (z : ℤ) :=
  atBody (fun i => (v i).cell) z

def healRead (v : ℤ → SyncView s) (z : ℤ) : SyncView s :=
  let u := cleanObserve v z
  let f := freeze u (v z).clear
  let d := fun j => watch (paired u j ∧ ¬endCell j u.center.toHead)
    ((v (z+sign j)).depth j)
  ⟨{healSync u (v z).depth with frozen := f.1},d,f.2⟩

def afterHit (s : Level) : ℕ → ℤ → SyncView s
  | 0 => oneAge s
  | n+1 => healRead (afterHit s n)

variable (s) (n : ℕ) (i : ℤ)

/-- The position and membership are unchanged
throughout this projection. -/
theorem end_position :
    (afterHit s n i).cell.addr.val = residueAt s i ∧
    (afterHit s n i).cell.kind = .member := by
  induction n with
  | zero => exact ⟨(tile_data (early s (decide (i < 0))) 0 i).1,rfl⟩
  | succ n ih => exact ih

/-- At the left colony end Watch-depth continues
to report one for the left side. -/
theorem one_left : ((afterHit s n 0).depth false).val = 1 := by
  cases n with
  | zero => exact (end_hit s).2.2.2
  | succ n =>
    let u := cleanObserve (afterHit s n) 0
    have e : endCell false u.center.toHead := by
      change (afterHit s n 0).cell.addr.val % (s.Q:ℤ) = endAddr s false
      rw [(end_position _ _ _).1]
      simp [residueAt,endAddr]
    change (watch (paired u false ∧ ¬endCell false u.center.toHead) _).val = 1
    simp [e,watch,count,healSpan,delta]

/-- All ages remain in the original two-letter
set. This rules out wrap-around and every cut. -/
theorem binary_age : (afterHit s n i).cell.age.val ≤ 1 := by
  induction n generalizing i with
  | zero => simp [afterHit,oneAge,early]; split <;> omega
  | succ n ih =>
    exact small_out (cleanObserve (afterHit s n) i) (afterHit s n i).depth
      (ih i) (fun j => ih (i+sign j))

end
end Gacs.Paper.Fourteen
