module

public import Gacs.Paper.Gap15.LiveGrant
public import Gacs.Paper.Gap15.Price

/-! G → 16.3, local unhurt case. Without any actual dead switch the full address residue survives every vertical change, including Finish. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

/-- Every actual live-to-live update preserves the residue
even when Finish changes a growth address into a member address. -/
theorem live_index {a b : Cell s} (w : switchesAsPrinted a b)
    (c : b.kind.live) : index a.toHead = index b.toHead := by
  rcases w with k|k
  · unfold index
    rw [k.2]
  have g := (finish_survives k c).2.2.1
  change index a.toHead = b.addr.val % (s.Q:ℤ)
  rw [g]
  exact (Int.emod_emod _ _).symm

/-- Actual physical tests on one column and its two possible
issuer sites. No premise that the column remains occupied. -/
structure Column (A : Scene s S D) (x : ℤ) (a b : Time) : Prop where
  ground : Ground A
  width : A.M.B = s.B
  low : A.M.P.lower = s.low
  high : A.M.P.upper = s.high
  ready : A.M.P.upper ≤ a
  check : ∀ v ∈ Set.Ioc a b, switch A.h x v →
    Fifteen.tested A ⟨x,v⟩ ∧ Fourteen.guard A.M A.h x v true
  other : ∀ j u, u ∈ Set.Icc a b → viewed A (Gap15.near A x j) u

def presentResidue (A : Scene s S D) (x : ℤ) (t : Time) (k : ℤ) :=
  (atCell A ⟨x,t⟩).kind.live ∧ index (atCell A ⟨x,t⟩).toHead = k

namespace Column
variable (c : Column A x a b)

include c in
/-- At a late live switch after the opening date, the
preceding switch follows the opening too. The bound uses
actual occupancy of its previous letter. -/
theorem previous (z : a+A.M.P.upper < t) (done : t ≤ b)
    (sw : switch A.h x t) (live : (atCell A ⟨x,t⟩).kind.live) :
    ∃ i, a < i ∧ switch A.h x i ∧ Seven.nextSwitch A.h x i t ∧
      ∃ u, i < u ∧ A.h x u = A.h x i ∧ producedAt A x u t := by
  have pos : 0 < t := zero_le.trans_lt z
  have r := c.ground.regular.right
  obtain ⟨i,y,w,_⟩ := Thirteen.prior c.ground.regular.finite pos sw
  obtain ⟨test,guard⟩ := c.check t ⟨le_self_add.trans_lt z,done⟩ sw
  have old : A.M.L.present (A.h x i) := by
    rcases prior_live A c.ground test live with ⟨bad,_⟩|⟨j,g,h⟩
    · exact (pos.ne' bad).elim
    have t' : leftValue A.h x t (A.h x i) := ⟨i,w.1,fun _ l k => throughout r w l.le k⟩
    rwa [left_unique t' g]
  have short := Fourteen.upper c.ground.tests w old (arm_self A.M guard) r
  obtain ⟨u,l,_,_,eq,d⟩ := observation c.ground.tests r c.ground.regular.finite y w old guard
  exact ⟨i,lt_of_add_lt_add_right (z.trans_le short),y,w,u,l,eq,d⟩

end Column

end
end Gacs.Paper.Seventeen.Locus
