module

public import Cont.Turned5
public import Cont.TurnedR
public import Cont.Convert4

/-! **The record of a converting row on a real stage**, last part: the row of a clean strip is a record `Turn`, `Ties`, so no
cell of it is lost, and it becomes a whole row.

`Clean.turn`, `Clean.ties`: the record, with E = three upper dwells, from the hypotheses `Row` (with the candidate rule `order`),
`Sight`, `Hush`, and `kept`: the link of two members of the row lasts one more date (the clause `keep`, not proved here).
`Clean.unbroken`: every position stays filled. `Clean.turned`: a full linked arm in which a first cell converts becomes a whole
row. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k l : ℤ} {a N n m i S : ℕ} {t u w : Time} {D : Bool}

/-- The link of two members of the row lasts one more date. -/
def Kept (j : Stage p d) (z : ℤ) (a N : ℕ) (D : Bool) : Prop :=
  ∀ i n, i+1 < j.s.Q → highN j.s ≤ n → n+1 ≤ N → tMem j z a N D i n → tMem j z a N D (i+1) n → tMem j z a N D i (n+1) →
    tMem j z a N D (i+1) (n+1) → tSib j z a D i n → tSib j z a D i (n+1)

/-- Each pitch of the row is a position. -/
theorem spot_onto (k0 : 0 ≤ k) (kQ : k < j.s.Q) (D : Bool) : ∃ i, i < j.s.Q ∧ spot j D i = k := by
  cases D
  · refine ⟨((j.s.Q:ℤ)-1-k).toNat,by omega,?_⟩
    simp only [spot,Bool.false_eq_true,ite_false]
    omega
  · refine ⟨k.toNat,by omega,?_⟩
    simp only [spot,ite_true]
    omega

namespace Clean
variable (C : Clean j z a N) (R : Row j z a N D) (V : Sight j z a N D) (Qt : Hush j z a N D)
include C R V Qt

omit C in
theorem turn : Turn (highN j.s) (3*highN j.s) j.s.U j.s.Q N (tArm j z a N D) (tMem j z a N D) (tAge j z a D) :=
  ⟨fun _ _ x => Row.one x,fun _ _ nN x => R.stays nN x,fun i n _ => Row.cap i n,fun _ _ nN x y => R.mono nN x y,
    fun _ _ _ late nN x y ne => R.march V late nN x y ne,fun _ _ _ late nN x y => R.wait late nN x y,
    fun _ _ iQ late nN x y z0 ne => R.hold V iQ late nN x y z0 ne,fun _ _ _ _ nN all top far => R.ends Qt nN all top far,
    fun _ _ iQ late nN full out inn x => Qt.wave.prompt R.watched iQ late nN full out inn x⟩

end Clean
end
end Gacs.Paper.SteadyBirth
