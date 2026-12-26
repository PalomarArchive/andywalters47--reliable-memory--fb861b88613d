module

public import Mine.RefillLoss
public import Mine.CleanHold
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

/-! How a member with a nonfatal load, such as a refill, can be marked or lost: it must first have been covered while it read a higher
load on a neighbour that was not dying. A neighbour that is already dying no longer dooms it. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15
open scoped Classical ENNReal
noncomputable section

/-- One call of the control on an unmarked member with a nonfatal load. -/
theorem loaded_second {s : Level} {u : Ten.Input (Repair s)} {w : Counter markDelay}
    (load : u.center.healing.val < healSpan) (old : u.center.decaying = false)
    (dry : ¬(u.center.doomed = true ∧ s.U-2*s.Q < u.center.age.val))
    (calm : ¬anyExposed u → ¬quickMark u w) (time : 1 < w.val) :
    (repairControl u w).2.1 = false ∧ w.val ≤ (repairControl u w).2.2.val+1 := by
  by_cases g : slowMark u w
  · have idle : ¬exhausted u.center := by
      rintro ⟨_,full|late⟩
      · omega
      exact dry late
    have m := dim_mark u w g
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
  have ex : ¬anyExposed u := fun h => g (.inl h)
  have low : ¬Fourteen.higher u := fun h => g (.inr ⟨h,calm ex⟩)
  exact loaded_call load old dry (fun _ => low) time

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {a t u w : Time}

/-- Marks and mark timers follow the control at every read between two member dates. -/
theorem marks_follow (hit : PhysicalRead j.A x w u) (before : member j.A x w) (after : member j.A x u) :
    ((j.fields.repair (j.h x u)).decaying,j.fields.delay (j.h x u)) =
      (repairControl (readAt j.fields x w) (j.fields.delay (j.h x w))).2 := by
  have live {t} (m : member j.A x t) : (j.A.F (j.h x t)).kind.live := by
    change (j.A.F (j.A.h x t)).kind.live
    rw [show (j.A.F (j.A.h x t)).kind = .member from m]
    trivial
  obtain ⟨_,_,real,q⟩ := j.clearClock.update _ _ hit.called
    (by rw [j.fields.actor]; exact live before) (by rw [j.fields.actor]; exact live after)
  rw [real ⟨atTime j.h w,x,rfl⟩] at q
  exact (congrArg (fun z => (z.2.1,z.2.2.1)) q).symm

/-- A member with a nonfatal load, such as a refill, stays unmarked for 1,549,000 dwells unless it is covered and reads a higher load on a
holder that is not dying. -/
theorem refill_second (run : MemberRun j.A x a t)
    (short : t ≤ a+((1549000:ℕ):Time)*j.s.high)
    (load : ∀ w ∈ Set.Icc a t, (j.fields.repair (j.h x w)).healing.val < healSpan)
    (old : (j.fields.repair (j.h x a)).decaying = false)
    (timer : j.fields.delay (j.h x a) = loaded markDelay)
    (dry : ∀ w ∈ Set.Icc a t, ¬((j.fields.repair (j.h x w)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h x w)).age.val))
    (calm : ∀ w r, PhysicalRead j.A x w r → r ∈ Set.Ioc a t →
      ¬anyExposed (readAt j.fields x w) → ¬quickMark (readAt j.fields x w) (j.fields.delay (j.h x w))) :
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
      change j.h x w = j.h x (g.date i) at agree
      have mk : markDelay = 3200000 := rfl
      rw [←agree] at o c safe l
      have call := loaded_second (u:=readAt j.fields x w) (w:=j.fields.delay (j.h x w))
        l o safe (calm w _ hit ⟨strict,later.2⟩) (by omega)
      have live : member j.A x w := by
        have h := run.live _ date
        change (j.A.F (j.h x (g.date i))).kind = .member at h
        rw [←agree] at h
        exact h
      have mark := j.marks_follow hit live (run.live _ later)
      rw [←mark] at call
      refine ⟨call.1,?_⟩
      have := call.2
      change _ ≤ (j.fields.delay (j.h x (g.date (i+1)))).val+1 at this
      omega
  have fin := all g.n le_rfl
  rw [g.last] at fin
  exact fin.1


/-- The only ways to lose a refill within 1,549,000 dwells of its birth. -/
theorem refill_loss_second (run : MemberRun j.A x a t)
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
      ¬anyExposed (readAt j.fields x v) ∧ higherLive (readAt j.fields x v) := by
  by_cases calm : ∀ v r, PhysicalRead j.A x v r → r ∈ Set.Ioc a t →
      ¬anyExposed (readAt j.fields x v) → ¬higherLive (readAt j.fields x v)
  · have m := run.live t ⟨run.first,le_rfl⟩
    have k₀ : (j.readControl x t).center.2.kind = .member := m
    have cold := refill_second run short load old timer dry
      (fun w r hit d off quick => calm w r hit d off quick.1)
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
end
end Gacs.Paper.Frontier
#print axioms Gacs.Paper.Frontier.Stage.refill_loss_second
