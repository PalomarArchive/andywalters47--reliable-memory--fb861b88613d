module

public import Gacs.Paper.S17.Relight.ScarLocate

/-! CLAUDE_1, 23 December 2026. §17.2. A lost bid with the date at which it is seen lost. The date of the read before it
is up to two dwells earlier; keeping the later date saves these two dwells. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Chain
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable [Gacs.Paper.Frontier.Shift] {p : Design} {d : ℝ} {j : Stage p d} {r : Rims j.s} {o z : ℤ} {i : ℕ} {a b t : Time}

/-- `LostBid` with its last date named. -/
def LostAt (j : Stage p d) (o : ℤ) (r : Rims j.s) (a b t : Time) : Prop :=
  ∃ (n m : ℕ) (v : Time), r.L ≤ n ∧ n < m ∧ m ≤ n+2 ∧ m < r.R ∧
    (m:ℤ) ≤ center j.s + (delta:ℤ) ∧ center j.s + (delta:ℤ) < r.R ∧
    a ≤ v ∧ v < t ∧ t < v+2*j.s.high ∧ t ≤ b ∧
    ¬member j.A (Seventeen.baseAt j.A o n) t ∧
    let z := Seventeen.baseAt j.A o m
    canGive (j.portal.repair (j.h z v)) true ∧
    (j.portal.repair (j.h z t)).wish false = .member ∧
    ¬canGive (j.portal.repair (j.h z t)) true

theorem LostAt.bid (h : LostAt j o r a b t) : LostBid j o r a b := by
  obtain ⟨n,m,v,h⟩ := h
  exact ⟨n,m,v,t,h⟩

theorem LostBid.at_ (h : LostBid j o r a b) : ∃ t, LostAt j o r a b t := by
  obtain ⟨n,m,v,t,h⟩ := h
  exact ⟨t,n,m,v,h⟩

/-- A bid seen lost near a missing pitch, once its sender is known to stand on our lattice. -/
theorem locate_at (way : r.rightward = true) (lo : r.L ≤ i) (_hi : i < r.R)
    (absent : ¬member j.A (Seventeen.baseAt j.A o i) t)
    (late : a+2*j.s.high ≤ t) (stop : t ≤ b)
    (after : Seventeen.baseAt j.A o i < z)
    (before : z < Seventeen.baseAt j.A o i + 3*j.M.B)
    (seen : seenLetter j.M.L (j.h z t)) (read : viewed j.A z t)
    (col : ∀ v, a ≤ v → v ≤ b → member j.A z v → z = o + (j.A.F (j.h z v)).addr.val * j.M.B)
    (bid : (j.portal.repair (j.h z t)).wish false = .member)
    (gone : ¬canGive (j.portal.repair (j.h z t)) true) :
    LostAt j o r a b t := by
  have day : j.s.high ≤ t := by
    rw [two_mul] at late
    exact le_add_self.trans (le_add_self.trans late)
  obtain ⟨v,vt,lateV,paid⟩ := dated_rival seen read day bid
  have av : a ≤ v := le_of_add_le_add_right (late.trans lateV.le)
  have live : member j.A z v := paid.1
  have high := right_limit paid
  have eq := col v av (vt.le.trans stop) live
  let h := (j.A.F (j.h z v)).addr.val
  have order : (i:ℤ) < h := by
    by_contra! fail
    apply after.not_ge
    rw [eq]
    exact add_le_add_right (mul_le_mul_of_nonneg_right fail (by positivity : (0:ℤ) ≤ j.M.B)) _
  have limit : h ≤ center j.s + (delta:ℤ) := high
  simp only [Rims.rightward,ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not] at way
  have near : h < (i:ℤ)+3 := by
    by_contra! fail
    apply before.not_ge
    rw [eq]
    change o+(i:ℤ)*j.M.B+3*j.M.B ≤ _
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right fail (by positivity : (0:ℤ) ≤ j.M.B)) _
  have atK : z = Seventeen.baseAt j.A o h.toNat := by
    change z = o+(h.toNat:ℤ)*j.M.B
    rw [Int.toNat_of_nonneg (by omega)]
    exact eq
  refine ⟨i,h.toNat,v,lo,by omega,by omega,by omega,by omega,way,av,vt,lateV,stop,absent,?_⟩
  rw [atK] at paid bid gone
  exact ⟨paid,bid,gone⟩

theorem fence_locate_at {e : j.RecoveryWindow} {c l : Time}
    (w : Seventeen.Fence j.fields (e.opening r) e.y 45 l c b)
    (held : Seventeen.Fence.border j.A (e.opening r) e.y 45 c b)
    (early : c+5632*j.s.high ≤ a)
    (way : r.rightward = true) (lo : r.L ≤ i) (hi : i < r.R)
    (absent : ¬member j.A (Seventeen.baseAt j.A e.y i) t)
    (late : a+2*j.s.high ≤ t) (stop : t ≤ b)
    (after : Seventeen.baseAt j.A e.y i < z)
    (before : z < Seventeen.baseAt j.A e.y i + 3*j.M.B)
    (seen : seenLetter j.M.L (j.h z t))
    (bid : (j.portal.repair (j.h z t)).wish false = .member)
    (gone : ¬canGive (j.portal.repair (j.h z t)) true) :
    LostAt j e.y r a b t := by
  have loc : Seventeen.around j.A (e.opening r) 45 z := by
    refine ⟨_,RecoveryWindow.in_opening lo hi,?_⟩
    change |z-Seventeen.baseAt j.A e.y i| ≤ (45:ℤ)*j.M.B
    rw [abs_le];omega
  have atT : a ≤ t := le_self_add.trans late
  have read := w.scans _ loc _ ⟨le_self_add.trans (w.warm.le.trans (le_self_add.trans (early.trans atT))),stop⟩
  exact locate_at way lo hi absent late stop after before seen read
    (fun v av vb live => donor_column w held loc (early.trans av) vb live) bid gone
end
end Gacs.Paper.Frontier.Stage.Chain
#print axioms Gacs.Paper.Frontier.Stage.Chain.locate_at
