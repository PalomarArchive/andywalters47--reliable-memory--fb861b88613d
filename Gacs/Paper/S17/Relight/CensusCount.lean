module

public import Gacs.Paper.S17.Relight.CensusGoal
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

/-! §17.2. Charge every failed seed to a real loss and count the survivors. -/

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

namespace RecoveryWindow
variable {e : j.RecoveryWindow}



namespace Spread
variable {u w z : Time} {dir : Bool} {n : ℕ}


theorem beginAt (j : Stage p d) (v : Time) : start j v = v+51190*j.s.high := by
  change v+45490*j.s.high+5700*j.s.high = _
  ring

theorem deadline (j : Stage p d) (v : Time) : last j v ≤ v+60000000*j.s.high := by
  have eq : last j v = v+57656633*j.s.high := by
    unfold last finish Slow.date
    rw [beginAt]
    push_cast
    ring
  rw [eq]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

theorem begin_before (j : Stage p d) (v : Time) : start j v ≤ last j v :=
  le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))

/-- An unstruck, uncharged pitch really is an old survivor with
its original address, even with legally staggered switch times. -/
theorem survivor (q : e.Urgent i v a b) (f : funded j.s)
    (on : k < j.s.Q) (clear : ¬e.scar k) (kept : ¬early e v a k) :
    MemberRun j.A (Seventeen.baseAt j.A e.y k) a (start j v) ∧
    here j e.y k (start j v) := by
  let y := Seventeen.baseAt j.A e.y k
  have init := q.live on clear
  have join : a ≤ start j v := by
    rw [beginAt];exact (init.first.trans q.land.drySide.le).trans le_self_add
  have stop := (begin_before j v).trans ((deadline j v).trans q.room.le)
  have life : MemberRun j.A y a (start j v) := by
    refine ⟨j.ground,join,?_,fun _ h => q.tested on clear h.1 (h.2.trans stop)⟩
    intro t h
    by_contra gone
    obtain ⟨w,from₀,to₀,sw,off,old⟩ := firstExit (x:=y)
      (P:=fun z => (j.A.F z).kind = .member) j.ground.regular.right
      j.ground.regular.finite h.1 (init.live _ ⟨le_rfl,init.first⟩) gone
    exact kept ⟨on,clear,w,⟨from₀,to₀.trans h.2⟩,sw,off,
      a,le_rfl,from₀,fun _ p => old _ p.1 p.2⟩
  exact ⟨life,life.live _ ⟨join,le_rfl⟩,q.still_at f on life⟩

/-- Of any 35 consecutive positions, at most 21 can be directly
compromised, including the guard margins. Fewer than 14 genuine
losses outside those leave at least one original address. -/
theorem one_left (hit : ∃ k < j.s.Q, e.scar k) (small : ¬cluster e v a)
    (end₀ : n+35 ≤ j.s.Q) :
    ∃ k ∈ Finset.Ico n (n+35), ¬e.scar k ∧ ¬early e v a k := by
  obtain ⟨l,r,_,_,width,within⟩ := scar_interval hit
  let w := Finset.Ico n (n+35)
  let bad := w.filter (early e v a)
  have low : bad.card < 14 := lt_of_not_ge (fun g => small ⟨n,end₀,g⟩)
  by_contra! gone
  have part : w ⊆ Finset.Ico l r ∪ bad := by
    intro k hk
    have where₀ := Finset.mem_Ico.mp hk
    by_cases off : e.scar k
    · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr (within k (by omega) off))
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk,gone k hk off⟩)
  have charge := (Finset.card_le_card part).trans (Finset.card_union_le _ _)
  dsimp only [w] at charge
  rw [Nat.card_Ico,Nat.card_Ico] at charge
  unfold delta at width
  omega
end Spread
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
