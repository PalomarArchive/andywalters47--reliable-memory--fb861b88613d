module

public import Middle22.LongSpan
public import Mine.RefillQuick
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

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {z a t w : Time}

/-- For 3,090,000 dwells after its birth a member's mark timer is far from running out. -/
theorem delay_left55 (run : MemberRun j.A x a t)
    (short : t ≤ a+((3090000:ℕ):Time)*j.s.high)
    (timer : j.fields.delay (j.h x a) = loaded markDelay) :
    100000 ≤ (j.fields.delay (j.h x t)).val := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have ticks : g.n ≤ 3097690 := j.grid_long run g short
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

/-- A marked refilled member with one side unlinked since date z is dead before z+267 dwells. -/
theorem open_death55 {side : Bool} (f : funded j.s) (run : MemberRun j.A x a t) (az : a ≤ z)
    (short : t ≤ a+((3090000:ℕ):Time)*j.s.high)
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
      (delay_left55 (run.until ai it) (it.trans short) timer)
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
