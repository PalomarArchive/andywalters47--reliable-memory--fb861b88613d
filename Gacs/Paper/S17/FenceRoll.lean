module

public import Gacs.Paper.S17.FenceLate

/-! §17.2. Account for a whole physical Purge window on a wrong retained column, retaining both residue and age through a cut. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}

open Fifteen (atCell)
open Gap15 (near viewed belonging loadAt)
open Locus
variable {j : Bool} {n m K : ℕ} {o : ℤ} {u v c : Time} {I : Set ℤ}
namespace Fence
variable (w : Fence f I o K a c b)
include w

omit w in
/-- A surviving update backwards costs one age, including
the update that converts an extension to a member at Finish. -/
theorem previous (trace : Locus.Holding A x u t) (law : Gap15.Table A)
    (old : durable (atCell A ⟨x,t⟩) m) : durable (atCell A ⟨x,u⟩) (m+trace.n) := by
  let r := fun i => (A.F (trace.letters i)).toCell
  have back (n k : ℕ) (l : n ≤ trace.n) (e : durable (r n) k) :
      durable (r 0) (k+n) := by
    induction n generalizing k with
    | zero => exact e
    | succ n ih =>
      have step := trace.move n l
      have d : durable (r n) (k+1) := by
        rcases law.switch _ _ step with keep|finish
        · by_cases mem : (r n).kind = .member
          · exact .inl mem
          have unit : (r (n+1)).age.val ≤ (r n).age.val + 1 := law.unit step mem
          have right := e.resolve_left (fun m => mem (keep.1.trans m))
          exact .inr (by omega)
        have prior : (r n).age.val = s.U-1 := finish.1
        exact .inr (by omega)
      rw [show k+n.succ=k+1+n by omega]
      exact ih _ (by omega) d
  unfold atCell at old ⊢
  rw [←trace.first]
  rw [←trace.last] at old
  exact back trace.n m le_rfl old

/-- A wrong member or old nonmember 46 dwells after warmup
was present throughout the preceding 266-dwell suffix up to
that cutoff. Every preceding reading has the same residue. -/
theorem rollback (guard : pass A I o K a c b) (loc : x ∈ I)
    (enough : c+46*A.M.P.upper ≤ u) (le : u ≤ t) (end' : t ≤ b)
    (price : t ≤ u+266*A.M.P.upper)
    (bad : stray A o x t) (old : durable (atCell A ⟨x,t⟩) m) (cap : m ≤ 40000) :
    stray A o x u ∧ Locus.residue A x u = Locus.residue A x t ∧
      durable (atCell A ⟨x,u⟩) (m+401) := by
  let r := c+44*A.M.P.upper
  have begin₀ : a ≤ r := le_self_add.trans (w.warm.le.trans le_self_add)
  have late : r+A.M.P.upper < u := by
    have pos := A.M.P.pos.trans_le A.M.P.ordered
    refine lt_of_lt_of_le ?_ enough
    rw [show r+A.M.P.upper=c+45*A.M.P.upper by unfold r; ring]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) pos) _
  have start : r ≤ u := le_self_add.trans late.le
  have col := w.tail loc begin₀ end'
  have held₀ := w.held guard loc (start.trans le) end' bad (old.more cap)
  obtain ⟨live,eq⟩ := col.preserved w.work.table held₀ late le le_rfl ⟨bad.1,rfl⟩
  have seen := w.surveyed loc (w.warm.le.trans (le_self_add.trans enough)) (le.trans end')
  obtain ⟨trace⟩ := col.lifetime (z':=⟨x,t⟩) le
    (fun v k => col.old_live held₀ (late.trans_le k.1) k.2 w.work.table bad.1)
    late le_rfl seen (end'.trans (w.short'.trans (add_le_add_left begin₀ _)))
  rw [col.high] at price
  exact ⟨⟨live,by unfold Twelve.colony;rw [eq];exact bad.2⟩,eq,
    (previous trace w.work.table old).more (Nat.add_le_add_left (trace.calls price) _)⟩
end Fence

end
end Gacs.Paper.Seventeen
