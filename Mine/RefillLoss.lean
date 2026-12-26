module

public import Mine.CleanLoss
public import Mine.RefillLoad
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

/-! What can kill a refilled member whose load stays below healSpan. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15
open scoped Classical ENNReal
noncomputable section

/-- One control call on an unmarked member with a nonfatal load. -/
theorem loaded_call {s : Level} {u : Ten.Input (Repair s)} {w : Counter markDelay}
    (load : u.center.healing.val < healSpan) (old : u.center.decaying = false)
    (dry : ¬(u.center.doomed = true ∧ s.U-2*s.Q < u.center.age.val))
    (calm : ¬anyExposed u → ¬Fourteen.higher u) (time : 1 < w.val) :
    (repairControl u w).2.1 = false ∧ w.val ≤ (repairControl u w).2.2.val+1 := by
  by_cases ex : anyExposed u
  · have idle : ¬exhausted u.center := by
      rintro ⟨_,full|late⟩
      · omega
      exact dry late
    have m := slow_mark u w ex
    refine ⟨?_,?_⟩
    · refine Bool.eq_false_iff.mpr fun bad => ?_
      rcases m.2.1.mp bad with was|now
      · rw [old] at was; exact Bool.noConfusion was
      rcases now with one|done
      · omega
      exact idle done
    rw [m.2.2]
    have ne : w.val ≠ 0 := by omega
    have no : w.val ≠ 1 := by omega
    simp [waitStep,ne,no]
    omega
  rw [clear_mark u w ex (calm ex)]
  refine ⟨rfl,?_⟩
  have := w.isLt
  change w.val ≤ markDelay+1
  omega

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {a t w : Time}

/-- For 1,549,000 dwells after its birth a refilled member with a nonfatal load
is unmarked, unless it was once covered while reading a higher load. -/
theorem refill_hold (run : MemberRun j.A x a t)
    (short : t ≤ a+((1549000:ℕ):Time)*j.s.high)
    (load : ∀ w ∈ Set.Icc a t, (j.fields.repair (j.h x w)).healing.val < healSpan)
    (old : (j.fields.repair (j.h x a)).decaying = false)
    (timer : j.fields.delay (j.h x a) = loaded markDelay)
    (dry : ∀ w ∈ Set.Icc a t, ¬((j.fields.repair (j.h x w)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h x w)).age.val))
    (calm : ∀ w r, PhysicalRead j.A x w r → r ∈ Set.Ioc a t →
      ¬anyExposed (readAt j.fields x w) → ¬Fourteen.higher (readAt j.fields x w)) :
    (j.fields.repair (j.h x t)).decaying = false := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have ticks : g.n ≤ 2*1549000+2 := j.grid_span run g short
  have all (i : ℕ) (h : i ≤ g.n) :
      (j.fields.repair (j.h x (g.date i))).decaying = false ∧
      markDelay ≤ (j.fields.delay (j.h x (g.date i))).val+i := by
    induction i with
    | zero =>
      rw [g.first]
      exact ⟨old,by rw [timer]; exact le_rfl⟩
    | succ i ih =>
      have prev := Nat.le_of_succ_le h
      obtain ⟨o,c⟩ := ih prev
      by_cases eq : j.h x (g.date (i+1)) = j.h x (g.date i)
      · rw [eq]; exact ⟨o,by omega⟩
      obtain ⟨w,hit,agree⟩ := PairGrid.active (A:=j.A) g run h eq
      have date : g.date i ∈ Set.Icc a t := ⟨(g.point prev).1,(g.point prev).2.1⟩
      have later : g.date (i+1) ∈ Set.Icc a t := ⟨(g.point h).1,(g.point h).2.1⟩
      have strict : a < g.date (i+1) :=
        g.first.symm.trans_lt (g.strict 0 (i+1) (Nat.succ_pos i) h)
      have safe := dry _ date
      have l := load _ date
      have live := run.active date
      change j.h x w = j.h x (g.date i) at agree
      change (j.A.F (j.h x (g.date i))).kind.live at live
      rw [←agree] at l o c safe live
      obtain ⟨_,_,real,q⟩ := j.clearClock.update _ _ hit.called
        (by rw [j.fields.actor]; exact live) (by rw [j.fields.actor]; exact run.active later)
      rw [real ⟨atTime j.h w,x,rfl⟩] at q
      have mk : markDelay = 3200000 := rfl
      have call := loaded_call (u:=readAt j.fields x w) (w:=j.fields.delay (j.h x w))
        l o safe (calm w _ hit ⟨strict,later.2⟩) (by omega)
      have mark := congrArg (fun z => (z.2.1,z.2.2.1)) q
      change (repairControl (readAt j.fields x w) (j.fields.delay (j.h x w))).2 =
        ((j.fields.repair (j.h x (g.date (i+1)))).decaying,
          j.fields.delay (j.h x (g.date (i+1)))) at mark
      rw [mark] at call
      refine ⟨call.1,?_⟩
      have := call.2
      change _ ≤ (j.fields.delay (j.h x (g.date (i+1)))).val+1 at this
      omega
  have fin := all g.n le_rfl
  rw [g.last] at fin
  exact fin.1

/-- The only ways to lose such a member: its own Finish, a side without support and at most
21 pitches behind it, or having earlier been covered beside a higher load. -/
theorem refill_loss (run : MemberRun j.A x a t)
    (short : t ≤ a+((1549000:ℕ):Time)*j.s.high)
    (load : ∀ w ∈ Set.Icc a t, (j.fields.repair (j.h x w)).healing.val < healSpan)
    (old : (j.fields.repair (j.h x a)).decaying = false)
    (timer : j.fields.delay (j.h x a) = loaded markDelay)
    (dry : ∀ w ∈ Set.Icc a t, ¬((j.fields.repair (j.h x w)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h x w)).age.val))
    (act : PhysicalRead j.A x t w) (lost : ¬member j.A x w) :
    (Control.ending (j.readControl x t) ∧
      (Control.cells (j.readControl x t)).center.doomed = true) ∨
    (∃ side, ¬supportsAt (Control.cells (j.readControl x t)) side ∧
      ((j.readControl x t).center.2.depth (!side)).val ≤ delta) ∨
    ∃ v r, PhysicalRead j.A x v r ∧ r ∈ Set.Ioc a t ∧
      ¬anyExposed (readAt j.fields x v) ∧ Fourteen.higher (readAt j.fields x v) := by
  by_cases calm : ∀ v r, PhysicalRead j.A x v r → r ∈ Set.Ioc a t →
      ¬anyExposed (readAt j.fields x v) → ¬Fourteen.higher (readAt j.fields x v)
  · have m := run.live t ⟨run.first,le_rfl⟩
    have k₀ : (j.readControl x t).center.2.kind = .member := m
    have cold := refill_hold run short load old timer dry calm
    rcases departure (j.physical (atTime j.h t) x _ act.called) m lost with done|⟨_,_,why⟩
    · exact .inl done
    rcases why with ⟨side,blocked,_,thin|kind|final⟩|⟨hot,_⟩
    · exact .inr (.inl ⟨side,blocked,thin⟩)
    · exact (kind k₀).elim
    · exact (dry t ⟨run.first,le_rfl⟩ final).elim
    exact Bool.noConfusion (cold.symm.trans hot)
  push Not at calm
  obtain ⟨v,r,hit,date,shut,high⟩ := calm
  exact .inr (.inr ⟨v,r,hit,date,shut,high⟩)

end Stage
#print axioms Stage.refill_loss
end
end Gacs.Paper.Frontier
