module

public import Gacs.Paper.S17.Relight.SupportTrace

/-! §17.2. Convert each earlier physical read to a retained backing link. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}


namespace Support
variable {r : Rims j.s} {u : Time} {n : ℕ}


/-- Read one hop at its own date. Lasting.permanent then gives
that link at the turn, although different links may have different
observation times. -/
theorem Fixed.step (h : Fixed j x r a b) (f : funded j.s)
    (turn : k < r.length) (small : n < delta) (stop : t ≤ b)
    (seen : ReadDepth j x r a b t k n) :
    ReadDepth j x r a b t k (n+1) ∧ j.heldPair x t (rearIndex r k n) := by
  let y := Seventeen.baseAt j.A x (r.behind k n)
  let d := !r.rightward
  obtain ⟨left,z,⟨early,late⟩,high⟩ := seen
  have at₀ : a ≤ z := le_self_add.trans (le_self_add.trans early)
  have zz : z ≤ b := late.trans stop
  have warm : j.M.P.upper ≤ z :=
    le_trans (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 41))
      (le_add_self.trans (le_self_add.trans early))
  have pay : delta-(n+1)+1 < depthAt j.A y z d := by
    rw [show delta-(n+1)+1=delta-n by omega]
    exact high
  obtain ⟨w,wz,delay,amount,met,interior,_⟩ :=
    depth_step j.ground (actualStrict j).watch
      (inspect (h.safe (r.behind k n) (r.enough turn small.le)) at₀ zz)
      (left.active ⟨at₀,zz⟩) warm pay
  have fw : since j a (n+1) ≤ w := by
    rw [step_price _ _ small] at early
    exact le_of_add_le_add_right (early.trans delay.le)
  have age : a+41*j.M.P.upper ≤ w := le_self_add.trans fw
  have l : a ≤ w := le_self_add.trans age
  have wt := wz.le.trans late
  have row : w ∈ Set.Icc a b := ⟨l,wt.trans stop⟩
  have eq := pitches (j:=j) x turn small
  have right := h.peer f (r.enough turn small) row eq (left.live w row) interior met
  constructor
  · refine ⟨right,w,⟨fw,wt⟩,?_⟩
    rwa [←eq]
  have held := right.during le_rfl (l.trans wt) stop
  refine measured turn small ⟨left.live t ⟨l.trans wt,stop⟩,right.live t ⟨l.trans wt,stop⟩,eq,?_⟩
  rw [←eq] at held
  exact Lasting.permanent f (left.during le_rfl (l.trans wt) stop) held age wt met

/-- The depth trace on a single surviving donor certifies the whole
simultaneous rear, with no synchronization of its read dates. -/
theorem Fixed.chain (h : Fixed j x r a b) (f : funded j.s)
    (turn : k < r.length) (stop : t ≤ b)
    (seen : ReadDepth j x r a b t k 0) (small : n < delta) :
    j.heldPair x t (rearIndex r k n) := by
  have advance (m) (bound : m ≤ delta) : ReadDepth j x r a b t k m := by
    induction m with
    | zero => exact seen
    | succ m ih => exact (h.step f turn bound stop (ih (by omega))).1
  exact (h.step f turn small stop (advance n small.le)).2

end Support
end Stage

end
end Gacs.Paper.Frontier
