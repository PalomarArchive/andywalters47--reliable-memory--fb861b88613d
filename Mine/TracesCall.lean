module

public import Mine.TracesLocal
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

/-! How a cold member gets its mark: at a read with no open side and a live higher neighbour. After such a read
it lives at least 130 dwells more. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15
open scoped Classical ENNReal
noncomputable section

/-- A call that does not see all sides closed and a live higher load leaves a cold eligible cell cold. -/
theorem quiet_call {s : Level} {u : Ten.Input (Repair s)} {w : Counter markDelay}
    (load : u.center.healing.val < healSpan) (old : u.center.decaying = false)
    (dry : ¬(u.center.doomed = true ∧ s.U-2*s.Q < u.center.age.val))
    (calm : ¬(¬anyExposed u ∧ quickMark u w)) (time : 1 < w.val) :
    (repairControl u w).2.1 = false := by
  by_cases ex : slowMark u w
  · refine Bool.eq_false_iff.mpr fun bad => ?_
    rcases (dim_mark u w ex).2.1.mp bad with was|now
    · rw [old] at was; exact Bool.noConfusion was
    rcases now with one|⟨_,full|late⟩
    · omega
    · omega
    exact dry late
  have shut : ¬anyExposed u := fun k => ex (.inl k)
  have low : ¬Fourteen.higher u := fun k => ex (.inr ⟨k,fun l => calm ⟨shut,l⟩⟩)
  rw [clear_mark u w shut low]

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {z a t w : Time}

/-- The read that marked a member that was cold at z and is marked at t. -/
theorem mark_cause (run : MemberRun j.A x a t) (az : a ≤ z) (zt : z ≤ t)
    (short : t ≤ a+((1549000:ℕ):Time)*j.s.high)
    (timer : j.fields.delay (j.h x a) = loaded markDelay)
    (load : ∀ w ∈ Set.Icc z t, (j.fields.repair (j.h x w)).healing.val < healSpan)
    (dry : ∀ w ∈ Set.Icc z t, ¬((j.fields.repair (j.h x w)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h x w)).age.val))
    (cold : (j.fields.repair (j.h x z)).decaying = false)
    (hot : (j.fields.repair (j.h x t)).decaying = true) :
    ∃ o r, PhysicalRead j.A x o r ∧ r ∈ Set.Ioc z t ∧ ¬anyExposed (readAt j.fields x o) ∧
      higherLive (readAt j.fields x o) := by
  by_contra! none
  have part := run.during az zt le_rfl
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x part.first
  have all (i : ℕ) (h : i ≤ g.n) : (j.fields.repair (j.h x (g.date i))).decaying = false := by
    induction i with
    | zero => rw [g.first]; exact cold
    | succ i ih =>
      have prev := Nat.le_of_succ_le h
      have o := ih prev
      by_cases eq : j.h x (g.date (i+1)) = j.h x (g.date i)
      · rw [eq]; exact o
      obtain ⟨w,hit,agree,mark⟩ := repair_step g part h eq
      have date : g.date i ∈ Set.Icc z t := ⟨(g.point prev).1,(g.point prev).2.1⟩
      have strict : z < g.date (i+1) :=
        g.first.symm.trans_lt (g.strict 0 (i+1) (Nat.succ_pos i) h)
      have safe := dry _ date
      have l := load _ date
      have c := delay_left (run.until (az.trans date.1) date.2)
        (date.2.trans short) timer
      rw [←agree] at l o c safe
      have call := quiet_call (u:=readAt j.fields x w) (w:=j.fields.delay (j.h x w))
        l o safe (fun k => none w _ hit ⟨strict,(g.point h).2.1⟩ k.1 k.2.1) (by omega)
      rw [mark] at call
      exact call
  have fin := all g.n le_rfl
  rw [g.last] at fin
  exact Bool.noConfusion (fin.symm.trans hot)

/-- A member cold at z and lost marked at t lives more than 130 dwells after z. -/
theorem hot_late (run : MemberRun j.A x a t) (az : a ≤ z) (zt : z ≤ t)
    (short : t ≤ a+((1549000:ℕ):Time)*j.s.high)
    (timer : j.fields.delay (j.h x a) = loaded markDelay)
    (load : ∀ w ∈ Set.Icc z t, (j.fields.repair (j.h x w)).healing.val < healSpan)
    (dry : ∀ w ∈ Set.Icc z t, ¬((j.fields.repair (j.h x w)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h x w)).age.val))
    (cold : (j.fields.repair (j.h x z)).decaying = false)
    (hot : (j.fields.repair (j.h x t)).decaying = true)
    (test : ∀ o r, PhysicalRead j.A x o r → r ∈ Set.Ioc z t → guard j.M j.A.h x o true)
    (last : j.dieLeft x t ≤ 1) : z+((130:ℕ):Time)*j.s.high ≤ t := by
  obtain ⟨o,r,hit,date,shut,_⟩ := mark_cause run az zt short timer load dry cold hot
  have ar : a ≤ r := az.trans date.1.le
  have zo := max_lt date.1 hit.before
  have here : member j.A x o := by
    unfold member
    rw [←hit.held _ (le_max_right z o) zo]
    exact run.live _ ⟨az.trans (le_max_left _ _),zo.le.trans date.2⟩
  have full : j.dieLeft x r = 264 := by
    refine reset_paid (j.physical (atTime j.h o) x _ hit.called) here (run.live r ⟨ar,date.2⟩) ?_
    rintro ⟨dir,live,un,leg⟩
    refine shut ⟨dir,live,fun q => un ?_,leg⟩
    exact (actual_pair (portal:=j.portal) (fun _ => rfl) j.ground (test o r hit date) (read_link q)).1
  by_contra! quick
  have tail := run.during ar date.2 le_rfl
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x tail.first
  have ticks : g.n ≤ 2*130+2 := j.grid_span tail g (quick.le.trans (add_le_add_left date.1.le _))
  have spent := j.spent_run tail g (fun w => Fourteen.left w.death) spend_death
  change j.dieLeft x r ≤ j.dieLeft x t+g.n at spent
  omega
end Stage
end
end Gacs.Paper.Frontier
#print axioms Gacs.Paper.Frontier.Stage.mark_cause
#print axioms Gacs.Paper.Frontier.Stage.hot_late
