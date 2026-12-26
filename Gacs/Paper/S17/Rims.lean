module

public import Gacs.Paper.S17.Turn

/-! Lemma 17.2(3–5) → §20. Select the usable exposed rim
from the actual post-purge interval. A loss of an entire end
can use 2Δ addresses. An interior loss uses at most Δ. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene)
variable {s : Level} {S D : Type}

/-- Addresses L through R−1 are the possibly missing ones.
Either side may have disappeared, but a whole colony cannot. -/
structure Rims (s : Level) where
  L : ℕ
  R : ℕ
  le : L ≤ R
  inside : R ≤ s.Q
  ends : R-L ≤ 2*delta
  middle : 0 < L → R < s.Q → R-L ≤ delta

namespace Rims
variable (r : Rims s)
def length := r.R-r.L

/-- True approaches from the left, false from the right.
Use the right-hand donor whenever it can legally offer.
At exact equality the inclusive Δ guard allows its offer,
and that donor wins the printed tie. -/
def rightward := if center s + (delta:ℤ) < r.R then true else false
def addr (i : ℕ) := if r.rightward then r.L+i-1 else r.R-i

def point (A : Scene s S D) (x : ℤ) (i : ℕ) := x+(r.addr i:ℤ)*A.M.B

/-- The selected first donor is a surviving address, even
for a gap touching the end or a completely empty gap. -/
theorem donor : r.addr 0 < s.Q ∧
    (r.addr 0 < r.L ∨ r.R ≤ r.addr 0) ∧
    (r.rightward = true → 0 < r.L) ∧
    (r.rightward = false → r.R < s.Q ∧ (r.R:ℤ) ≤ center s+delta) := by
  have y := (stages s).1
  have LE := r.le
  have inside₀ := r.inside
  have bound := r.ends
  have mid := r.middle
  have e : delta = 21 := rfl
  by_cases h : center s + (delta:ℤ) < r.R
  · unfold center at h
    simp [addr,rightward,center,h]; omega
  simp [addr,rightward,h]
  unfold center at h ⊢
  omega

/-- Every later index is a legal target inside the gap
and the immediately previous step has the matching address. -/
theorem motion {i : ℕ} (e : i < r.length) :
    r.L ≤ r.addr (i+1) ∧ r.addr (i+1) < r.R ∧
    (r.addr (i+1):ℤ) = (r.addr i:ℤ)+sign r.rightward := by
  have h := r.donor.2.2
  unfold Rims.length at e
  cases q : r.rightward <;> simp [q,addr,sign] at h ⊢ <;> omega

/-- The previous base is exactly the physical donor position
for the next target, on either side, for any robust body size. -/
theorem neighbor (A : Scene s S D) (x : ℤ) {i : ℕ} (e : i < r.length) :
    giver A.M (r.point A x (i+1)) r.rightward = r.point A x i := by
  unfold point giver
  rw [(r.motion e).2.2]
  cases j : r.rightward <;> simp [Ten.shift,sign] <;> ring

/-- All steps fit the inward exception or the old outward
test of 14.20. Both donor and recipient have legal addresses
and this is never the outward true end. -/
theorem can_aim {i : ℕ} (e : i < r.length) (c : Cell s)
    (m : c.addr.val = r.addr i) (k : c.kind = .member) :
    directionOK (!r.rightward) c ∧ ¬legitimate c r.rightward := by
  have y := r.motion e
  have v := r.inside
  have d : innerAddr s c.addr.val := by
    have : i ≤ r.length := e.le
    have g := r.donor.2.2
    unfold Rims.length at this
    unfold innerAddr
    cases j : r.rightward <;> simp [addr,j] at m g <;> omega
  constructor
  · have q := r.donor.2.2
    have width := r.ends
    unfold directionOK
    cases j : r.rightward <;> simp [towards,addr,abs_le,rightward] at q m ⊢ <;>
      simp [Rims.rightward] at j <;> omega
  simp only [legitimate,k,Kind.extension,reduceCtorEq,exists_const,false_and,true_and,
    or_false]
  rw [endCell,index,Int.emod_eq_of_lt d.1 d.2]
  cases j : r.rightward <;> simp [j,sign,endAddr] at y ⊢ <;> omega

/-- Every missing address is visited once along the sweep. -/
theorem covers {i : ℕ} (a : r.L ≤ i) (b : i < r.R) :
    ∃ n, n < r.length ∧ r.addr (n+1) = i := by
  cases h : r.rightward
  · exact ⟨r.R-i-1,by unfold Rims.length; omega,by simp [addr,h]; omega⟩
  exact ⟨i-r.L,by unfold Rims.length; omega,by simp [addr,h]; omega⟩
end Rims

end
end Gacs.Paper.Seventeen
