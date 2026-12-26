module

public import Gacs.Paper.S17.RidgeReturn

/-! §17.2. The real recovery direction at a second interior loss. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
variable {dir : Bool}

/-- Paired physical control ports are actual successive
members. Modulo agreement fixes the child's true address
without demanding an age gap from Finish. -/
theorem shield_contact (kq : k < j.s.Q) (mq : m < j.s.Q)
    (diff : (m:ℤ) = k+sign dir)
    (first : (j.markAt x t).addr.val = k)
    (member₀ : member j.A (near j.A x dir) t)
    (pair : supportsAt (Control.cells (j.readControl x t)) dir) :
    (j.markAt (near j.A x dir) t).addr.val = m := by
  let u := Fields.nearby (A:=j.A) x t
  have adj : (ports j.M.L u).adjacent dir = true := pair.1.1
  have eq : (ports j.M.L u).side dir = j.h (near j.A x dir) t := by
    simp only [ports] at adj
    split at adj
    · rename_i present
      exact (unchanged j.M.L u dir present.1 present.2).1.trans
        (contactSite (A:=j.A) (x:=x) (t:=t) (j:=dir) adj)
    contradiction
  have kin := pair.1.2
  change siblings (j.occupant x t)
    (j.cell ((ports j.M.L u).side dir)).2.repair.toCell dir at kin
  rw [eq] at kin
  have indices := Thirteen.linked_mod kin
  change index (j.markAt (near j.A x dir) t).toHead =
    (index (j.markAt x t).toHead+sign dir) % j.s.Q at indices
  have reg := (j.registered member₀).2
  unfold index at indices
  have q₀ : (k:ℤ) < (p.lev j.n).Q := by exact_mod_cast kq
  have q₁ : (m:ℤ) < j.s.Q := by exact_mod_cast mq
  rw [Int.emod_eq_of_lt reg.1 reg.2,first,Int.emod_eq_of_lt (by omega) q₀,
    ←diff,Int.emod_eq_of_lt (by omega) q₁] at indices
  exact indices

/-- Reproducing a pitch from its outer neighbor requires
the actual issuing donor to be within Δ of the center. -/
theorem exterior_order (f : funded j.s) {u v : Time}
    (grant : Restored j.A x dir u v t) (run : MemberRun j.A x v t)
    (pos : (j.markAt x t).addr.val = m) :
    if dir then (m:ℤ)+1 ≤ center j.s + delta else center j.s - delta ≤ (m:ℤ)-1 := by
  let payer := near j.A x dir
  have member₀ := grant.held _ ⟨le_rfl,grant.ordered⟩
  have auth := (grant.born.issued member₀ (j.protocol f).heal).2.2.1.2.2.1
  have addr := grant.born.explainsAt.2.2.1
  rw [grant.born.observed.1] at addr
  rw [j.stored f run run.first le_rfl] at pos
  have place : (j.fields.repair (j.A.h payer u)).addr.val = (m:ℤ)+sign dir :=
    addr.trans (congrArg (fun z => z+sign dir) pos)
  unfold directionOK towards at auth
  rw [place] at auth
  have c : center (atLevel p.base j.n) = center j.s := rfl
  cases dir <;> simp only [sign,ite_true,Bool.false_eq_true,ite_false,abs_le] at auth ⊢ <;>
    omega
end Stage

end
end Gacs.Paper.Frontier
