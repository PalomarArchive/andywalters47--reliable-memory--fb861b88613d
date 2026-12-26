module

public import Gacs.Paper.S12.Kinds

/-! D12.3. The starting cell of the colony containing
a cell is not necessarily the starting cell of the colony
it originated from. Use Euclidean remainder even for
negative addresses. -/

@[expose] public section

namespace Gacs.Paper.Twelve

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

variable {s : Level}

def index (x : Head s) : ℤ := (x.addr:ℤ) % s.Q
def colony (z : ℤ) (x : Head s) := z - index x * s.B
def origin (z : ℤ) (x : Head s) := z - x.addr.val * s.B
def inner (z : ℤ) (x : Head s) := colony z x = origin z x
def consistent (z : ℤ) (x : Head s) (w : ℤ) (y : Head s) := origin z x = origin w y
def endCell (j : Bool) (x : Head s) := index x = endAddr s j
def neighborSite (s : Level) (z : ℤ) (j : Bool) := z + sign j * s.B

/-- The physical site in either direction agrees
with the neighborhood convention of §10. -/
theorem site_eq (z : ℤ) (j : Bool) :
    neighborSite s z j = Ten.shift z j s.B := by
  cases j <;> simp [neighborSite,Ten.shift,sign,sub_eq_add_neg]

/-- The current colony contains the given site at an
index in [0,Q), including for a negative address. -/
theorem located (z : ℤ) (x : Head s) :
    innerAddr s (index x) ∧ z = colony z x + index x * s.B := by
  have q : 0 < (s.Q:ℤ) := by have := (stages s).1; omega
  exact ⟨⟨Int.emod_nonneg _ q.ne',Int.emod_lt_of_pos _ q⟩,by unfold colony; omega⟩

/-- A cell is inner precisely when its raw address
itself belongs to [0,Q). -/
theorem inner_iff (z : ℤ) (x : Head s) : inner z x ↔ innerAddr s x.addr := by
  have p : (s.B:ℤ) ≠ 0 := by exact_mod_cast (limits s).2.1.ne'
  constructor
  · intro h
    have e : index x = x.addr.val := mul_right_cancel₀ p (sub_right_injective h)
    exact e ▸ (located z x).1
  · intro h
    have e := Int.emod_eq_of_lt h.1 h.2
    unfold inner colony index origin
    rw [e]

/-- In a legal record members are inner and both
kinds of extensions are outer. -/
theorem placed (z : ℤ) (x : Head s) (a : legal x) :
    (x.kind = .member → inner z x) ∧
    (∀ j, x.kind.extension j → ¬inner z x) := by
  simp only [inner_iff]
  constructor
  · intro h; simpa [legal,h] using a
  · intro j h
    rcases h with e|e <;> cases j <;>
      simp only [legal,e,arm,innerAddr,Bool.false_eq_true,ite_false,ite_true] at a ⊢ <;> omega

/-- Space consistency is exactly the local comparison
of consecutive signed addresses. -/
theorem adjacent_origin (z : ℤ) (j : Bool) (x y : Head s) :
    consistent z x (neighborSite s z j) y ↔ y.addr.val = x.addr.val + sign j := by
  have p : (s.B:ℤ) ≠ 0 := by exact_mod_cast (limits s).2.1.ne'
  unfold consistent origin neighborSite
  constructor
  · intro e
    apply mul_right_cancel₀ p
    rw [add_mul]
    omega
  · intro e; rw [e]; ring

/-- Membership of two adjacent physical positions in
the same colony compares their residues, independently
of their originating colonies. -/
theorem adjacent_colony (z : ℤ) (j : Bool) (x y : Head s) :
    colony z x = colony (neighborSite s z j) y ↔ index y = index x + sign j := by
  have p : (s.B:ℤ) ≠ 0 := by exact_mod_cast (limits s).2.1.ne'
  unfold colony neighborSite
  constructor
  · intro e
    apply mul_right_cancel₀ p
    rw [add_mul]
    omega
  · intro e; rw [e]; ring

/-- With a common origin, crossing into a different
colony occurs exactly at a colony end address. -/
theorem boundary (j : Bool) (x y : Head s) (adj : y.addr.val = x.addr.val + sign j) :
    index y = index x + sign j ↔ ¬endCell j x := by
  have q : 0 < (s.Q:ℤ) := by have := (stages s).1; omega
  obtain ⟨a,b⟩ := (located 0 x).1
  obtain ⟨c,d⟩ := (located 0 y).1
  constructor
  · intro l r
    cases j <;> simp only [endCell,endAddr,sign,Bool.false_eq_true,ite_true,ite_false] at l r <;>
      omega
  · intro l
    have lim : 0 ≤ index x + sign j ∧ index x + sign j < s.Q := by
      cases j <;> simp only [endCell,endAddr,sign,Bool.false_eq_true,ite_true,ite_false] at l ⊢ <;>
        omega
    rw [show index y = (index x + sign j) % s.Q from by
      unfold index; rw [adj,Int.emod_add_emod]]
    exact Int.emod_eq_of_lt lim.1 lim.2

end
end Gacs.Paper.Twelve
