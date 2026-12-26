module

public import Gacs.Paper.Gap15.ClockBudget

/-! G §16.4 → §20.2. Transport the same charged path across a committed age step or a blocking neighbor. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

/-- A new age has the entire p₁ interval available. The older
sample needed by a sharp inequality can be taken arbitrarily
close to the switch. It is in the history, not an interpolated age. -/
theorem Reserved.tick (paid : Reserved r h a i k d n)
    (same : j.x = i.x) (ag : age r h i k + 1 = age r h j l)
    (rad : radius r h j = radius r h i) (first : i.t < j.t)
    (last : j.t ≤ i.t+s.high) (live : 1 ≤ n) (loaded : m ≤ p₁)
    (held : ∀ t, i.t ≤ t → t < j.t → h i.x t = h i.x i.t) :
    Reserved r h a j l d m := by
  intro q site level dist after limit
  have far : q.t < j.t+(p₁:Time)*s.high :=
    limit.trans_le (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr loaded) zero_le) _)
  have spare : q.t-(p₁:Time)*s.high < j.t := by
    rcases le_total ((p₁:Time)*s.high) q.t with yes|no
    · exact (tsub_lt_iff_right yes).mpr far
    rw [tsub_eq_zero_of_le no]
    exact zero_le.trans_lt first
  let t := max i.t (q.t-(p₁:Time)*s.high)
  have it : i.t ≤ t := le_max_left _ _
  have tj : t < j.t := max_lt first spare
  have e : headAt r h ⟨i.x,t⟩ = headAt r h i := congrArg r.state (held _ it tj)
  have aa : age r h ⟨i.x,t⟩ k = age r h i k := by rw [age,age,e]
  have rr : radius r h ⟨i.x,t⟩ = radius r h i := by rw [radius,radius,e]
  obtain ⟨c,hc,path⟩ := paid.at_time (q:=⟨i.x,t⟩) rfl aa rr it (tj.trans_le last) live
  refine ⟨c+0,by omega,.step path (.march (site.trans same).symm ?_ ?_)
    (tj.le.trans after) (tsub_le_iff_right.mp (le_max_right _ _))⟩
  · rw [aa,ag,level]
  rw [rr,dist,rad]

/-- The two 16.4 delay directions. The neighbor is either
closer to the center at equal age or one unit earlier outside. -/
def DelayLink (r : Reader s L U) (h : History ℤ L.S) (i j : Event) (k l : ℕ) :=
  |i.x-j.x| = (s.B:ℤ) ∧
    ((age r h i k = age r h j l ∧ radius r h i+1 = radius r h j) ∨
     (age r h i k + 1 = age r h j l ∧ radius r h i = radius r h j+1))

/-- The debtor can keep this age through the remaining
countdown. The preceding read is included in the price. -/
theorem Timed.blocked (paid : Timed r h a i k d)
    (link : DelayLink r h i j k l) (date : i.t ≤ j.t) (lag : j.t < i.t+s.high)
    (rem : m ≤ Seventeen.pause) : Reserved r h a j l d m := by
  intro q site level dist after limit
  obtain ⟨c,hc,path⟩ := paid
  have why : Reason r h i q k l linkPrice 0 := by
    obtain ⟨loc,⟨e,f⟩|⟨e,f⟩⟩ := link
    · exact .inner (by rw [site,loc]) (e.trans level.symm) (f.trans dist.symm)
    exact .outer (by rw [site,loc]) (by rw [level,e]) (by rw [dist,f])
  exact ⟨c+0,by omega,.step path why (date.trans after) (limit.le.trans (reserve_lag lag rem))⟩

end
end Gacs.Paper.Frontier
