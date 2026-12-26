module

public import Gacs.Paper.S17.LeaderPersistence

/-! G → §16.1. An old extension or germ remains old at the actual switches paid for during the preceding Purge window. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

namespace Holding
variable (h : Holding A x u v)

/-- Losing one nonmember age unit per switch suffices.
A prior member cannot have given a live nonmember directly. -/
theorem older_role (law : Table A) (old : Mature (atCell A ⟨x,v⟩) m) :
    Mature (atCell A ⟨x,u⟩) (m+h.n) := by
  let r := fun i => (A.F (h.letters i)).toCell
  have back (n k : ℕ) (l : n ≤ h.n) (e : Mature (r n) k) :
      Mature (r 0) (k+n) := by
    induction n generalizing k with
    | zero => exact e
    | succ n ih =>
      have step := h.move n l
      have same : (r n).kind = (r (n+1)).kind := by
        rcases law.switch _ _ step with keep|finish
        · exact keep.1
        exact ((finish_survives finish e.live).2.2.2.2.resolve_left e.former)
      have no : (r n).kind ≠ .member := same ▸ e.former
      have unit : (r (n+1)).age.val ≤ (r n).age.val + 1 := law.unit step no
      have early := e.age
      have p : Mature (r n) (k+1) := ⟨step.2.1,no,by omega⟩
      rw [show k+n.succ=k+1+n by omega]
      exact ih (k+1) (by omega) p
  unfold atCell at old ⊢
  rw [←h.first]
  rw [←h.last] at old
  exact back h.n m le_rfl old

/-- A 266-period Purge window contains at most 401 switches,
including the first partially observed dwell. -/
theorem calls (short : v ≤ u+266*s.high) : h.n ≤ 401 := by
  have l := h.elapsed.trans (add_le_add_left short _)
  rw [add_assoc,←add_one_mul] at l
  have y := le_of_add_le_add_left l
  have ratio := (limits s).2.2.2.2
  apply (Nat.cast_le (α:=Time)).mp
  apply le_of_mul_le_mul_right _ (limits s).2.2.1
  apply le_of_mul_le_mul_left _ (show 0 < (2:Time) by norm_num)
  have p := mul_le_mul_of_nonneg_left ratio (by positivity : (0:Time) ≤ 267)
  have s₀ := mul_le_mul_of_nonneg_left y (by norm_num : (0:Time) ≤ 2)
  rw [← NNReal.coe_le_coe]
  simp only [← NNReal.coe_le_coe,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat,
    NNReal.coe_natCast,NNReal.coe_one] at p s₀
  push_cast
  linarith [NNReal.coe_nonneg s.low]

end Holding

end
end Gacs.Paper.Seventeen.Locus
