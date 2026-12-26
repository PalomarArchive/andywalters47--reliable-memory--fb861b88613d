module

public import Mine.RefillCause
public import Gacs.Paper.S17Control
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

/-! A marked member that stays open on one side is dead within 267 dwells. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15
open scoped Classical ENNReal
noncomputable section

/-- One control call costs the mark timer at most one tick, whatever it reads. -/
theorem delay_call {s : Level} {u : Ten.Input (Repair s)} {w : Counter markDelay}
    (time : 1 < w.val) : w.val ≤ (repairControl u w).2.2.val+1 := by
  have top := w.isLt
  by_cases ex : slowMark u w
  · rw [(dim_mark u w ex).2.2]
    have ne : w.val ≠ 0 := by omega
    have no : w.val ≠ 1 := by omega
    simp [waitStep,ne,no]
    omega
  by_cases hi : Fourteen.higher u
  · rw [fast_mark u w (fun k => ex (.inl k)) (by_contra fun k => ex (.inr ⟨hi,k⟩))]
    change w.val ≤ markDelay+1
    omega
  rw [clear_mark u w (fun k => ex (.inl k)) hi]
  change w.val ≤ markDelay+1
  omega

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {z a t w : Time}

/-- The repair fields written by one changing step of a member column. -/
theorem repair_step (g : PairGrid j.A.h x x a t) (run : MemberRun j.A x a t) {i : ℕ}
    (h : i+1 ≤ g.n) (ne : j.h x (g.date (i+1)) ≠ j.h x (g.date i)) :
    ∃ w, PhysicalRead j.A x w (g.date (i+1)) ∧ j.h x w = j.h x (g.date i) ∧
      (repairControl (readAt j.fields x w) (j.fields.delay (j.h x w))).2 =
        ((j.fields.repair (j.h x (g.date (i+1)))).decaying,
          j.fields.delay (j.h x (g.date (i+1)))) := by
  have prev := Nat.le_of_succ_le h
  obtain ⟨w,hit,agree⟩ := PairGrid.active (A:=j.A) g run h ne
  have date : g.date i ∈ Set.Icc a t := ⟨(g.point prev).1,(g.point prev).2.1⟩
  have later : g.date (i+1) ∈ Set.Icc a t := ⟨(g.point h).1,(g.point h).2.1⟩
  have live := run.active date
  change j.h x w = j.h x (g.date i) at agree
  change (j.A.F (j.h x (g.date i))).kind.live at live
  rw [←agree] at live
  obtain ⟨_,_,real,q⟩ := j.clearClock.update _ _ hit.called
    (by rw [j.fields.actor]; exact live) (by rw [j.fields.actor]; exact run.active later)
  rw [real ⟨atTime j.h w,x,rfl⟩] at q
  exact ⟨w,hit,agree,congrArg (fun z => (z.2.1,z.2.2.1)) q⟩

/-- For 1,549,000 dwells after its birth a member's mark timer is far from running out. -/
theorem delay_left (run : MemberRun j.A x a t)
    (short : t ≤ a+((1549000:ℕ):Time)*j.s.high)
    (timer : j.fields.delay (j.h x a) = loaded markDelay) :
    100000 ≤ (j.fields.delay (j.h x t)).val := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have ticks : g.n ≤ 2*1549000+2 := j.grid_span run g short
  have mk : markDelay = 3200000 := rfl
  have clock (i : ℕ) (h : i ≤ g.n) :
      markDelay ≤ (j.fields.delay (j.h x (g.date i))).val+i := by
    induction i with
    | zero => rw [g.first,timer]; exact le_rfl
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

/-- Over a short stretch where every read finds it open, an unmarked member stays unmarked. -/
theorem open_hold (run : MemberRun j.A x z t)
    (short : t ≤ z+((400:ℕ):Time)*j.s.high)
    (load : ∀ w ∈ Set.Icc z t, (j.fields.repair (j.h x w)).healing.val < healSpan)
    (timer : 100000 ≤ (j.fields.delay (j.h x z)).val)
    (dry : ∀ w ∈ Set.Icc z t, ¬((j.fields.repair (j.h x w)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h x w)).age.val))
    (bare : ∀ w r, PhysicalRead j.A x w r → r ∈ Set.Ioc z t → anyExposed (readAt j.fields x w))
    (cold : (j.fields.repair (j.h x z)).decaying = false) :
    (j.fields.repair (j.h x t)).decaying = false := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have ticks : g.n ≤ 2*400+2 := j.grid_span run g short
  have all (i : ℕ) (h : i ≤ g.n) :
      (j.fields.repair (j.h x (g.date i))).decaying = false ∧
      100000 ≤ (j.fields.delay (j.h x (g.date i))).val+i := by
    induction i with
    | zero => rw [g.first]; exact ⟨cold,timer⟩
    | succ i ih =>
      have prev := Nat.le_of_succ_le h
      obtain ⟨o,c⟩ := ih prev
      by_cases eq : j.h x (g.date (i+1)) = j.h x (g.date i)
      · rw [eq]; exact ⟨o,by omega⟩
      obtain ⟨w,hit,agree,mark⟩ := repair_step g run h eq
      have date : g.date i ∈ Set.Icc z t := ⟨(g.point prev).1,(g.point prev).2.1⟩
      have strict : z < g.date (i+1) :=
        g.first.symm.trans_lt (g.strict 0 (i+1) (Nat.succ_pos i) h)
      have safe := dry _ date
      have l := load _ date
      rw [←agree] at l o c safe
      have call := loaded_call (u:=readAt j.fields x w) (w:=j.fields.delay (j.h x w))
        l o safe (fun shut => (shut (bare w _ hit ⟨strict,(g.point h).2.1⟩)).elim) (by omega)
      rw [mark] at call
      refine ⟨call.1,?_⟩
      have := call.2
      change _ ≤ (j.fields.delay (j.h x (g.date (i+1)))).val+1 at this
      omega
  have fin := all g.n le_rfl
  rw [g.last] at fin
  exact fin.1

/-- A marked refilled member with one side unlinked since date z is dead before z+267 dwells. -/
theorem open_death {side : Bool} (f : funded j.s) (run : MemberRun j.A x a t) (az : a ≤ z)
    (short : t ≤ a+((1549000:ℕ):Time)*j.s.high)
    (load : ∀ w ∈ Set.Icc a t, (j.fields.repair (j.h x w)).healing.val < healSpan)
    (timer : j.fields.delay (j.h x a) = loaded markDelay)
    (dry : ∀ w ∈ Set.Icc a t, ¬((j.fields.repair (j.h x w)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h x w)).age.val))
    (inner : ¬endCell side (j.markAt x t).toHead)
    (gap : ∀ w ∈ Set.Icc z t, ¬Gap15.neighborsAt j.A x side w)
    (hot : (j.fields.repair (j.h x t)).decaying = true) :
    t < z+267*j.s.high := by
  by_contra! long
  obtain ⟨e,he⟩ := exists_add_of_le long
  let u : Time := z+j.s.high+e
  have ut : u+266*j.s.high = t := by rw [he]; ring
  have zu : z+j.s.high ≤ u := le_self_add
  have au : a ≤ u := az.trans (le_self_add.trans zu)
  have ule : u ≤ t := ut ▸ le_self_add
  have ends (w) (h : w ∈ Set.Icc a t) : ¬endCell side (j.markAt x w).toHead := by
    unfold endCell index at inner ⊢
    rw [j.stored f run h.1 h.2,←j.stored f run run.first le_rfl]
    exact inner
  have marked (i) (ui : u ≤ i) (it : i ≤ t) : (j.fields.repair (j.h x i)).decaying = true := by
    by_contra no
    have ai := au.trans ui
    refine Bool.noConfusion ((open_hold (run.during ai it le_rfl) ?_
      (fun w h => load w ⟨ai.trans h.1,h.2⟩)
      (delay_left (run.until ai it) (it.trans short) timer)
      (fun w h => dry w ⟨ai.trans h.1,h.2⟩) ?_ (Bool.eq_false_iff.mpr no)).symm.trans hot)
    · rw [←ut]
      exact add_le_add ui (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
    intro w r hit date
    have zw : z ≤ w := by
      have h : z+j.s.high < w+j.s.high := (zu.trans ui).trans_lt (date.1.trans hit.short)
      exact (lt_of_add_lt_add_right h).le
    have wt : w ≤ t := hit.before.le.trans date.2
    have m : (j.A.F (j.A.h x w)).kind = .member := run.live w ⟨az.trans zw,wt⟩
    exact ⟨side,(member_exposed _ _ m).mpr
      ⟨fun q => gap w ⟨zw,wt⟩ (read_link q),ends w ⟨az.trans zw,wt⟩⟩⟩
  refine (actualPurge j).paid (run.during au ule le_rfl).run
    (fun i l h => run.active ⟨au.trans l,h⟩) ut.le ?_
  intro i y l h act live
  have zi : z ≤ i := le_self_add.trans (zu.trans l)
  have m : (j.A.F (j.A.h x i)).kind = .member := run.live i ⟨au.trans l,h⟩
  have alive : (j.A.F (j.A.h x i)).kind.live := by rw [m]; trivial
  refine (j.physical (atTime j.A.h i) x y act).countdown alive live
    (.inr (.inr (.inr (.inl ⟨marked i l h,side,alive,?_,?_⟩))))
  · intro q
    have adj := q.1
    have sib := q.2
    change (view j.A.M.L j.A.F j.A.M.B (atTime j.A.h i) x).adjacent side at adj
    have eq := (location j.A.M.L j.A.F adj).2.2
    change siblings (j.A.F (j.A.h x i)).toCell
      ((view j.A.M.L j.A.F j.A.M.B (atTime j.A.h i) x).side side).toCell side at sib
    rw [eq] at sib
    exact gap i ⟨zi,h⟩ sib
  intro cov
  rcases cov with c|c|c|c
  · exact ends i ⟨au.trans l,h⟩ c.2
  · have q := c.1
    change (j.A.F (j.A.h x i)).kind.extension side at q
    rw [m] at q
    simp [Kind.extension] at q
  · obtain ⟨⟨k,q⟩,_⟩ := c
    exact Kind.noConfusion (m.symm.trans q)
  exact Kind.noConfusion (m.symm.trans c.1)

end Stage
end
end Gacs.Paper.Frontier
#print axioms Gacs.Paper.Frontier.Stage.open_hold
#print axioms Gacs.Paper.Frontier.Stage.delay_left
#print axioms Gacs.Paper.Frontier.Stage.open_death
