module

public import Gacs.Paper.S17.ApertureCount
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2. Actual surviving runs forbid the saturated donor branch before a first loss. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
namespace Chain
open RecoveryWindow
variable {r : Rims j.s} {dir : Bool} {n : ℕ} {u : Time}

variable (g : StripOn j x r a b) (lo : r.L ≤ k) (hi : k < r.R)
include g lo hi

/-- Induct on the number of surviving new members. Every
grant reads either a zero old lip, or a strictly smaller stock
including the interior donor but excluding the recipient. -/
theorem StripOn.load (f : funded j.s) (walls : zeros j x r a b)
    (start : a ≤ t) (stop : t ≤ b)
    (live : member j.A (Seventeen.baseAt j.A x k) t) :
    loadAt j.fields ⟨Seventeen.baseAt j.A x k,t⟩ ≤ (stock j x r t).card := by
  suffices ∀ n m t, r.L ≤ m → m < r.R → a ≤ t → t ≤ b →
      member j.A (Seventeen.baseAt j.A x m) t → (stock j x r t).card ≤ n →
      loadAt j.fields ⟨Seventeen.baseAt j.A x m,t⟩ ≤ n from
    this _ k t lo hi start stop live le_rfl
  intro n
  induction n with
  | zero =>
    intro m t l h _ _ mem small
    have inStock : m ∈ stock j x r t := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨l,h⟩,mem⟩
    exact False.elim ((Finset.card_pos.mpr ⟨m,inStock⟩).not_ge small)
  | succ n ih =>
    intro m t l h at₁ tb mem small
    have tested := g.inspect m (h.trans_le r.inside)
    obtain ⟨z,w,d,aw,birth⟩ := restoration j.ground (j.protocol f).table tested
      (g.young m l h) tb mem ⟨a,⟨le_rfl,at₁⟩,g.empty m l h⟩
    have run : MemberRun j.A (Seventeen.baseAt j.A x m) w t :=
      ⟨j.ground,birth.ordered,birth.held,fun _ e =>
        tested.check (.inl rfl) (aw.le.trans e.1) (e.2.trans tb)⟩
    have q := birth.born.issued (birth.held _ ⟨le_rfl,birth.ordered⟩) (j.protocol f).heal
    have price : loadAt j.fields ⟨Seventeen.baseAt j.A x m,w⟩ =
        loadAt j.fields ⟨near j.A (Seventeen.baseAt j.A x m) d,z⟩ + 1 := q.2.2.2.2
    apply (run.falls j.clearClock).trans
    rw [price]
    apply Nat.succ_le_succ
    have parent := (birth.parent j.ground (j.protocol f) tested aw (birth.ordered.trans tb)).1
    obtain ⟨r',eq,inOrWall⟩ := g.next l h d
    rw [eq] at parent ⊢
    have zt := birth.before.le.trans birth.ordered
    rcases inOrWall with ⟨l',h'⟩|lip'
    · have az : a ≤ z := le_of_not_gt (fun early =>
        g.empty r' l' h' (parent.live _ ⟨early.le,aw.le⟩))
      have off : ¬member j.A (Seventeen.baseAt j.A x m) z := fun a =>
        Kind.noConfusion (q.1.symm.trans a)
      exact ih _ _ l' h' az (zt.trans tb) (parent.live _ ⟨le_rfl,birth.before.le⟩)
        (Nat.le_of_lt_succ ((g.step_count l h az zt tb mem off).trans_le small))
    rw [walls _ lip' _ (aw.trans birth.short) (zt.trans tb)]
    exact Nat.zero_le n
end Chain
end Stage

end
end Gacs.Paper.Frontier
