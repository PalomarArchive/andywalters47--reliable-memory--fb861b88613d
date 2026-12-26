module

public import Gacs.Paper.S17.WarmWatch
public import Gacs.Paper.Frontier.Count

/-! §17.2. Read the unique possible activation chain from a missing end. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

/-- Index l lies strictly beyond k toward the indicated end. -/
def outwardOf (r : Bool) (k l : ℕ) := if r then k<l else l<k

/-- A valid immediate neighbor occupies exactly the next pitch,
with no intermediate address in the relevant direction. -/
theorem pitch_adjacent (j : Stage p d) (x : ℤ) {r : Bool} {k : ℕ}
    (inside : innerAddr j.s ((k:ℤ)+sign r)) :
    ∃ l < j.s.Q, near j.A (Seventeen.baseAt j.A x k) r = Seventeen.baseAt j.A x l ∧
      outwardOf r k l ∧ (∀ n, outwardOf (!r) l n → n=k ∨ outwardOf (!r) k n) := by
  cases r <;> simp only [innerAddr,sign,Bool.false_eq_true,ite_false,ite_true] at inside
  · refine ⟨k-1,by omega,?_,by unfold outwardOf; simp;omega,?_⟩
    · have a := (j.pitch_next x (k-1)).2
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at a
      exact a
    simp only [outwardOf,Bool.not_false,ite_true]
    omega
  refine ⟨k+1,by omega,(j.pitch_next x k).1,?_,?_⟩
  · simp [outwardOf]
  simp only [outwardOf,Bool.not_true,Bool.false_eq_true,ite_false]
  omega

def outwardClear (j : Stage p d) (x : ℤ) (r : Bool) (k : ℕ) (t : Time) :=
  ∀ l < j.s.Q, outwardOf r k l → ¬member j.A (Seventeen.baseAt j.A x l) t

/-- A rephase requires two physically present matched members.
At an open flank the outward one is impossible. -/
theorem unopposed {r : Bool}
    (clear : j.outwardClear x r k t)
    (index : (j.data (Seventeen.baseAt j.A x k) t).repair.addr.val = k)
    (clock : Bool → Depth) :
    ¬Seventeen.moves (Control.pulseRead (j.inputAt (Seventeen.baseAt j.A x k) t)) clock := by
  rintro ⟨dir,h⟩
  have fit := h.2.2.2.1 r
  have pos := fit.2.that.2
  rw [fit.2.next] at pos
  change innerAddr j.s ((j.data (Seventeen.baseAt j.A x k) t).repair.addr.val + sign r) at pos
  rw [index] at pos
  obtain ⟨l,loc,step,beyond,_⟩ := pitch_adjacent j x pos
  have see := (j.nearby (i:=r) (x:=Seventeen.baseAt j.A x k) (t:=t) fit.1).2
  change _ = j.data (near j.A (Seventeen.baseAt j.A x k) r) t at see
  rw [step] at see
  apply clear l loc beyond
  change (j.data (Seventeen.baseAt j.A x l) t).kind = .member
  rw [←see]
  exact fit.2.that.1

end Stage

end
end Gacs.Paper.Frontier
