module

public import Gacs.Paper.S17.ClockCarry

/-! 17.2 → deadline. Use actual asynchronous reads for every registered writer, with an explicit exception at a still pending opening observation and a separate Finish test. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}
namespace Stage
variable (j : Stage p d) {x : ℤ} {r : Bool} {n : ℕ} {a u b t : Time}

/-- A member keeps its color through one run. -/
theorem run_tone (run : MemberRun j.A x a b) (time : t ∈ Set.Icc a b) :
    (j.markAt x t).color = (j.markAt x a).color := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x time.1
  have bit := j.earlier_bit g ⟨run.ground,time.1,fun w h => run.live w ⟨h.1,h.2.trans time.2⟩,
    fun w h => run.tests w ⟨h.1,h.2.trans time.2⟩⟩ j.retained (n:=g.n) le_rfl
  rwa [g.last] at bit

/-- A single real age change needs the opening test only if its
observation predates this pair. Its dating bound is retained for
the two-dwell strong-link argument of §15.17. -/
theorem checked_one {y : ℤ} (g : PairGrid j.A.h x y a b)
    (pos : Gap15.near j.A x r = y)
    (left : MemberRun j.A x a b) (right : MemberRun j.A y a b)
    (bit : j.retainedBit x a b) (hue : (j.markAt x a).color = (j.markAt y a).color)
    {k : ℕ} (kn : k < g.n)
    (prior : j.outstanding x r a b ∨ a+j.A.M.P.upper ≤ g.date (k+1))
    (change : (j.markAt x (g.date (k+1))).age ≠ (j.markAt x (g.date k)).age) :
    ∃ i, i ≤ k ∧ k ≤ i+2 ∧ g.date (k+1) < g.date (i+1)+j.A.M.P.upper ∧
      (∀ w, i ≤ w → w ≤ k → j.markAt x (g.date w) = j.markAt x (g.date i)) ∧
      CheckedWrite (fun z => j.markAt x (g.date z))
        (fun z => j.markAt y (g.date z)) r i k 2 := by
  have ne : j.A.h x (g.date (k+1)) ≠ j.A.h x (g.date k) := by
    intro eq
    apply change
    dsimp only [markAt]
    rw [eq]
  obtain ⟨v,e,eq⟩ := PairGrid.active (A:=j.A) g left kn ne
  have at₀ := g.point kn.le
  have at₁ := g.point (i:=k+1) kn
  have time : g.date (k+1) ∈ Set.Ioc a b :=
    ⟨at₀.1.trans_lt (g.strict _ _ (Nat.lt_succ_self _) kn),at₁.2.1⟩
  have m : member j.A x v := by
    unfold member
    rw [eq]
    exact left.live _ ⟨at₀.1,at₀.2.1⟩
  have ch : (j.markAt x (g.date (k+1))).age ≠ (j.markAt x v).age := by
    unfold markAt
    rw [eq]
    exact change
  have paid : guard j.M j.A.h x v true ∧ member j.A y v ∧
      j.markAt y (max a v) = j.markAt y v := by
    rcases prior with l|l
    · exact j.actual_read pos left right l time e ch
    have z : a ≤ v := le_of_add_le_add_right (l.trans e.short.le)
    have h : v ∈ Set.Icc a b := ⟨z,e.before.le.trans time.2⟩
    exact ⟨left.tests _ h,right.live _ h,by rw [max_eq_right z]⟩
  obtain ⟨test,heard,earlier⟩ := paid
  have tone : (j.markAt x v).color = (j.markAt y v).color := by
    have one : (j.markAt x v).color = (j.markAt x a).color := by
      have h := j.run_tone left (t := g.date k) ⟨at₀.1,at₀.2.1⟩
      unfold markAt at h ⊢
      rw [eq]
      exact h
    have two : (j.markAt y v).color = (j.markAt y a).color := by
      rw [←earlier]
      exact j.run_tone right ⟨le_max_left _ _,max_le left.first (e.before.le.trans time.2)⟩
    exact one.trans (hue.trans two.symm)
  obtain ⟨i,l,pay,_,above,held,observed⟩ := PairGrid.row_of_read (A:=j.A) g left right
    ((limits j.s).2.2.2.2) kn e
  have see : j.markAt y (g.date i) = j.markAt y v := by
    refine Eq.trans ?_ earlier
    unfold markAt
    rw [observed]
  have center := held i le_rfl l
  refine ⟨i,l,pay,e.short.trans_le (add_le_add_left ((le_max_right _ _).trans above.le) _),?_,?_⟩
  · intro w d f
    dsimp only [markAt]
    rw [held _ d f,center]
  have actual := j.clock_at (r:=r) e m (left.live _ ⟨at₁.1,at₁.2.1⟩)
    (by rwa [pos]) test (by rw [pos];exact tone) ch
  rw [pos] at actual
  have use : ClockAction (j.markAt x (g.date i)) (j.markAt y (g.date i))
      (j.markAt x (g.date (k+1))) r (j.countAt x (g.date i)) := by
    rw [see]
    unfold markAt countAt
    rw [center]
    exact actual
  exact ClockAction.measured (n:=g.n) (C:=fun d => j.countAt x (g.date d))
    use (fun _ l₀ => j.counter_back g left l₀) (l.trans kn.le)
    (j.cut_at g left right bit kn l e center)

/-- Cold March debt and the measured lag bound on the two
columns supply every ordinary signed update in a kept member.
Only observations spanning the opening remain explicit,
together with the actual program's bit output. -/
theorem checked_at {y : ℤ} (g : PairGrid j.A.h x y a b)
    (pos : Gap15.near j.A x r = y) (fund : Gap15.funded j.s)
    (left : MemberRun j.A x a b) (right : MemberRun j.A y a b)
    (prior : j.outstanding x r a b) (bit : j.retainedBit x a b)
    (hue : (j.markAt x a).color = (j.markAt y a).color) :
    CheckedColumn (fun i => j.markAt x (g.date i))
      (fun i => j.markAt y (g.date i)) r 2 g.n := by
  constructor
  · intro k h
    have z := g.point (i:=k+1) h
    have w := g.point h.le
    exact (j.stored fund left z.1 z.2.1).trans (j.stored fund left w.1 w.2.1).symm
  intro k kn change
  obtain ⟨i,l,h,_,held,call⟩ :=
    j.checked_one g pos left right bit hue kn (Or.inl prior) change
  exact ⟨i,l,h,held,call⟩

end Stage
end
end Gacs.Paper.Frontier
