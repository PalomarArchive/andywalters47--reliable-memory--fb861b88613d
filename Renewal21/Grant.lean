module

public import Renewal21.Pin

/-! §15.16 and §16.4. After a dead switch, trace the first switch of the
final membership suffix. A nonmember conversion is tested at its real
predecessor. There is no elapsed time bound. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1100000

variable {s : Level} {a b t u v w : Time} {o x y : ℤ} {n k m l : ℕ}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)

open Gap15 Seventeen.Locus
namespace Doom
variable {j}

theorem later_grant (f : Gap15.funded j.s) (col : Column j.A x a t)
    (now : belonging j.A o x t)
    (none : ∀ u ∈ Set.Ioc a t, ¬j.physicalConversion o u)
    (trouble : ¬Column.unbroken j.A x a t) :
    ∃ u v side, Taken j.A x a t o u v side := by
  unfold Column.unbroken at trouble
  push Not at trouble
  obtain ⟨d,⟨after,upto⟩,act,off⟩ := trouble
  have bad : ¬memberLetter j.A o x (j.A.h x d) := by
    intro h
    apply off
    have k : (atCell j.A ⟨x,d⟩).kind = .member := h.2
    rw [k];trivial
  obtain ⟨u,v,lo,sw,step,hi,prev,live⟩ := enters col.ground.regular.right
    col.ground.regular.finite (memberLetter j.A o x) act upto bad now
  have lt := after.trans (lo.trans_lt step.1)
  have test := col.check v ⟨lt,hi⟩ step.2.1
  have mem : belonging j.A o x v := live _ ⟨le_rfl,hi⟩
  have active : (atCell j.A ⟨x,v⟩).kind.live := by rw [mem.2]; trivial
  have r := col.ground.regular.right
  have old : j.A.M.L.present (j.A.h x u) := by
    rcases prior_live j.A col.ground test.1 active with ⟨z,_⟩|⟨_,value,present⟩
    · exact False.elim ((zero_le.trans_lt lt).ne' z)
    have b₀ : leftValue j.A.h x v (j.A.h x u) :=
      ⟨u,step.1,fun _ a₁ b₁ => throughout r step a₁.le b₁⟩
    rwa [left_unique b₀ value]
  obtain ⟨i,y,lag,upper',eq,read⟩ :=
    observation col.ground.tests r col.ground.regular.finite sw step old test.2
  have vi := (lt_add_of_pos_right i (quarter_pos j.s)).trans_le lag
  have held : holdsUntil j.A x i v := fun _ l₁ =>
    (throughout r step (y.le.trans l₁.1) l₁.2).trans eq.symm
  have table := j.table f
  have inert : ¬(atCell j.A ⟨x,i⟩).kind.live := by
    intro live'
    have earlier : (atCell j.A ⟨x,u⟩).kind.live := by
      simpa only [atCell,eq] using live'
    have previous : (atCell j.A ⟨x,u⟩).kind = .member := by
      by_contra different
      obtain ⟨k,on,hx⟩ := aligned mem
      apply none v ⟨lt,hi⟩
      refine ⟨k,on,u,?_⟩
      rw [← hx]
      exact ⟨sw,step,mem,earlier,different⟩
    have same : (atCell j.A ⟨x,i⟩).kind = .member := by
      simpa only [atCell,eq] using previous
    have fit : baseAt j.A ⟨x,i⟩ = baseAt j.A ⟨x,v⟩ := by
      by_contra diff
      have motion := table.switch _ _ (Table.vertical read live' active)
      obtain ⟨_,_,outer,_,_⟩ := changed_origin _ _ x active motion diff
      exact outer ((inner_iff x _).mp ((placed x _ (j.legal_read x i)).1 same))
    have past : memberLetter j.A o x (j.A.h x i) := ⟨fit.trans mem.1,same⟩
    rw [eq] at past
    exact prev past
  rcases table.inward read held inert active (Or.inr mem.2) with z|⟨side,grant⟩
  · have c := z.1
    rw [mem.2] at c; contradiction
  exact ⟨i,v,side,after.trans (lo.trans_lt y),lag,hi,upper',step.2.1,grant,live⟩

theorem stays_without_conversion (f : Gap15.funded j.s) (col : Column j.A x a t)
    (now : belonging j.A o x t)
    (none : ∀ u ∈ Set.Ioc a t, ¬j.physicalConversion o u)
    (past : ∀ u ∈ Set.Ico a t, closedRow j o (atTime j.h u)) :
    Column.unbroken j.A x a t := by
  by_contra absent
  obtain ⟨u,v,r,found⟩ := later_grant f col now none absent
  have issued := (found.grant.issued (found.kept _ ⟨le_rfl,found.latest⟩).2
    (j.protocol f).heal).2.2.1
  have donor := found.parent (j.table f) col
  have delay : 0 < j.s.low/4 := by have := (limits j.s).2.2.1;positivity
  have date := (lt_add_of_pos_right u delay).trans_le (found.read.trans found.latest)
  have blocked := past u ⟨found.first.le,date⟩ _ donor.1 donor.2
  exact issued.2.2.2.2.2.1 ⟨blocked.2.1,blocked.1⟩

end Doom
end Stage
end
end Gacs.Paper.Frontier

