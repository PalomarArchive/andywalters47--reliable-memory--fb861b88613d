module

public import Mine.RefillQuick
public import Gacs.Paper.S11.Charged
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

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {a b t z s : Time}

/-- 1,549,000 high dwells cost at most 1,549,200 calls even with both partial endpoints. -/
theorem paid_dates (run : MemberRun j.A x a b) (g : PairGrid j.A.h x x a b)
    (short : b ≤ a+((1549000:ℕ):Time)*j.s.high) : g.n ≤ 1549200 := by
  by_contra! no
  have k : 1549199+1 < g.n := by omega
  have q := le_of_add_le_add_left ((interior_toll g run _ k).trans ((g.point k.le).2.1.trans short))
  have pos := j.A.M.P.pos
  have ratio : 1000000*j.A.M.P.upper ≤ 1000071*j.A.M.P.lower := by
    change 1000000 * (↑(upper j.s.plan.R j.s.n):Time) ≤
      1000071 * ↑(lower j.s.plan.R j.s.n)
    exact_mod_cast j.s.plan.tight j.s.n
  change (↑(1549199:ℕ):Time)*j.A.M.P.lower ≤ (↑(1549000:ℕ):Time)*j.A.M.P.upper at q
  rw [← NNReal.coe_le_coe] at ratio q
  rw [← NNReal.coe_lt_coe] at pos
  push_cast at ratio q pos
  linarith only [ratio,q,pos]

/-- The count left under uninterrupted residence. Adapted from Claude’s delay_left. -/
theorem protected_count (run : MemberRun j.A x a t)
    (short : t ≤ a+((1549000:ℕ):Time)*j.s.high)
    (timer : 1650000 ≤ (j.fields.delay (j.h x a)).val) :
    (j.fields.delay (j.h x a)).val ≤ (j.fields.delay (j.h x t)).val+1549200 := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have ticks := paid_dates run g short
  have clock (i : ℕ) (h : i ≤ g.n) :
      (j.fields.delay (j.h x a)).val ≤ (j.fields.delay (j.h x (g.date i))).val+i := by
    induction i with
    | zero => rw [g.first]; exact le_rfl
    | succ i ih =>
      have c := ih (Nat.le_of_succ_le h)
      by_cases eq : j.h x (g.date (i+1)) = j.h x (g.date i)
      · rw [eq]; omega
      obtain ⟨w,_,agree,mark⟩ := repair_step g run h eq
      rw [←agree] at c
      have call := delay_call (u:=readAt j.fields x w) (w:=j.fields.delay (j.h x w)) (by omega)
      rw [mark] at call
      change _ ≤ (j.fields.delay (j.h x (g.date (i+1)))).val+1 at call
      omega
  have fin := clock g.n le_rfl
  rw [g.last] at fin
  omega

/-- WideMouth.marked_live. Even reads across the protected date remain above the cutoff. -/
theorem protected_read (run : MemberRun j.A x a t)
    (short : t ≤ a+((1549000:ℕ):Time)*j.s.high)
    (timer : j.fields.delay (j.h x a) = loaded markDelay)
    (read : PhysicalRead j.A x s z) (whereZ : z ∈ Set.Ioc a t) :
    1650000 < (j.fields.delay (j.h x s)).val := by
  have high : (j.fields.delay (j.h x a)).val = 3200000 := by rw [timer]; rfl
  rcases le_total a s with sa|sa
  · have st := read.before.le.trans whereZ.2
    have := protected_count (run.until sa st) (st.trans short) (by omega)
    omega
  have same : j.h x a = j.h x s := read.held a sa whereZ.1
  rw [←same]
  omega

/-- TracesWorn.spent_open and TracesCause.open_since. Every intervening result
before an almost-spent read was below the cutoff. -/
theorem spent_cutoff (run : MemberRun j.A x a t) (h : a ≤ s)
    (short : t ≤ s+((1549000:ℕ):Time)*j.s.high)
    (spent : (j.fields.delay (j.h x t)).val < 100000) (sz : s ≤ z) (zt : z ≤ t) :
    (j.fields.delay (j.h x z)).val < 1650000 := by
  by_contra! over
  have := protected_count (run.during (h.trans sz) zt le_rfl)
    (short.trans (add_le_add_left sz _)) over
  omega

/-- At a low output the physical slow branch was forced by exposure
or by a higher count without a live higher neighbor. A covered live
exception from above the cutoff still writes at least the cutoff. -/
theorem low_geometric {L : Level} (u : Ten.Input (Repair L)) (w : Counter markDelay)
    (low : (repairControl u w).2.2.val < 1650000) : unsettled u := by
  by_cases slow : slowMark u w
  · rw [(dim_mark u w slow).2.2] at low
    rcases slow with open₀|⟨high,none⟩
    · exact .inl open₀
    refine .inr ⟨high,fun live => ?_⟩
    have big : 1650000 < w.val := lt_of_not_ge fun l => none ⟨live,.inr l⟩
    have nz : w.val ≠ 0 := by omega
    have no : w.val ≠ 1 := by omega
    simp [waitStep,nz,no] at low
    omega
  have off : ¬anyExposed u := fun k => slow (.inl k)
  by_cases h : Fourteen.higher u
  · rw [fast_mark u w off (by_contra fun k => slow (.inr ⟨h,k⟩))] at low
    exact False.elim ((by decide : ¬3200000 < 1650000) low)
  rw [clear_mark u w off h] at low
  exact False.elim ((by decide : ¬3200000 < 1650000) low)

end
end Gacs.Paper.Frontier.Stage
