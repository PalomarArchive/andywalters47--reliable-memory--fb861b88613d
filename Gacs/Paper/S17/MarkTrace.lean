module

public import Gacs.Paper.S17.MarkCalls

/-! §17.2 → first-loss Decay. A new flag after Purge must be traced to a specific immediate 14.22 observation. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}
namespace Stage
variable (j : Stage p d) {x : ℤ} {r : Bool} {n : ℕ} {a u b t : Time}

abbrev readControl (x : ℤ) (a : Time) :=
  j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.A.h a) x))

abbrev markLeft (x : ℤ) (a : Time) := markCredit (j.cell (j.A.h x a)).2
abbrev flagged (x : ℤ) (a : Time) := (j.cell (j.A.h x a)).2.decaying

/-- Project any one-call loss bound to the entire actual
member run, allowing a pending physical write on the first step. -/
theorem spent_run (r : MemberRun j.A x a b) (g : PairGrid j.A.h x x a b)
    (read : Control.D j.s → ℕ)
    (pay : ∀ {i : Ten.Input (Control.S j.s)} {d : Control.D j.s}, Control.Follows i d →
      i.center.2.kind.live → d.kind.live → read i.center.2 ≤ read d + 1) :
    read (j.cell (j.A.h x a)).2 ≤ read (j.cell (j.A.h x b)).2 + g.n := by
  let costAt := fun y => read (j.cell (j.A.h x y)).2
  have step (k) (l : k < g.n) :
      costAt (g.date k) ≤ costAt (g.date (k+1)) + 1 := by
    by_cases c : j.A.h x (g.date (k+1)) = j.A.h x (g.date k)
    · dsimp only [costAt]
      rw [c]
      exact Nat.le_succ _
    obtain ⟨v,e,eq⟩ := PairGrid.active (A:=j.A) g r l c
    have old : (j.cell (j.A.h x v)).2.kind.live := by
      rw [eq]
      have d := g.point l.le
      exact r.active ⟨d.1,d.2.1⟩
    have d := g.point (i:=k+1) l
    dsimp only [costAt]
    rw [←eq]
    exact pay (j.physical (atTime j.A.h v) x _ e.called) old (r.active ⟨d.1,d.2.1⟩)
  have cost (k) (l : k ≤ g.n) : costAt a ≤ costAt (g.date k) + k := by
    induction k with
    | zero => rw [g.first,Nat.add_zero]
    | succ k ih =>
      have := ih (Nat.le_of_succ_le l)
      have := step k l
      omega
  have out := cost _ le_rfl
  rw [g.last] at out
  exact out

/-- Across all actual calls, including the first outstanding
read, no more than the measured budget can be consumed. -/
theorem mark_credit (r : MemberRun j.A x a b) (short : b ≤ a+100000*j.M.P.upper) :
    j.markLeft x a ≤ j.markLeft x b + 150002 := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x r.first
  have price := short_grid g r (limits j.s).2.2.2.2 short
  exact (j.spent_run r g markCredit mark_paid).trans (Nat.add_le_add_left price _)

/-- A first new Decay flag appeared on a measured call, with
an identified input before the switch. The input can predate
the opening because observations have genuine lag. -/
def earlyCause (x : ℤ) (a b : Time) :=
  ∃ w ∈ Set.Ioc a b, ∃ v, PhysicalRead j.A x v w ∧
    member j.A x v ∧ j.flagged x v = false ∧ j.flagged x w = true ∧
    let i := Control.read (j.readControl x v)
    (anyExposed i ∧ Gap15.exhausted i.center) ∨
    (¬anyExposed i ∧ Fourteen.higher i)

/-- Within the recovery budget an unmarked cell with enough
credit can only acquire a flag by an immediate cause. In
particular its long continuous-exposure timer cannot expire. -/
theorem immediate (r : MemberRun j.A x a b) (short : b ≤ a+100000*j.M.P.upper)
    (clear : j.flagged x a = false) (time : 150004 ≤ j.markLeft x a)
    (hot : j.flagged x b = true) : j.earlyCause x a b := by
  obtain ⟨w,aw,wt,sw,yes,old⟩ := firstExit (x:=x)
    (P:=fun y => (j.cell y).2.decaying = false) j.ground.regular.right j.ground.regular.finite
    r.first clear (by change j.flagged x b ≠ false; simp [hot])
  obtain ⟨v,e⟩ := r.read_switch aw wt sw
  have late := max_lt aw e.before
  have eq := e.held _ (le_max_right _ _) late
  have kept : member j.A x v := by
    unfold member
    rw [←eq]
    exact r.live _ ⟨le_max_left _ _,late.le.trans wt⟩
  have off : j.flagged x v = false := by
    unfold flagged
    rw [←eq]
    exact old _ (le_max_left _ _) late
  have on₀ : j.flagged x w = true := Bool.eq_true_of_not_eq_false yes
  have prefixRun : MemberRun j.A x a (max a v) :=
    ⟨j.ground,le_max_left _ _,fun _ h => r.live _ ⟨h.1,h.2.trans (late.le.trans wt)⟩,
      fun _ h => r.tests _ ⟨h.1,h.2.trans (late.le.trans wt)⟩⟩
  have credit := j.mark_credit prefixRun (late.le.trans (wt.trans short))
  have very : 1 < j.markLeft x v := by
    unfold markLeft at time credit ⊢
    rw [eq] at credit
    omega
  have initial : (j.cell (j.A.h x v)).2.kind.live := by
    rw [show (j.cell (j.A.h x v)).2.kind = .member from kept]
    trivial
  exact ⟨w,⟨aw,wt⟩,v,e,kept,off,on₀,early_mark
    (j.physical (atTime j.A.h v) x _ e.called) initial (r.active ⟨aw.le,wt⟩) off on₀ very⟩

end Stage
end
end Gacs.Paper.Frontier
