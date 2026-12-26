module

public import Gacs.Paper.S17.ShoulderStart
public import Gacs.Paper.Gap15.ClockBodyDrift

/-! A clean member stays clean beside an open hole. Exposure alone cannot
load it, and cannot mark it before the mark timer runs out. Only a loaded
neighbour, seen while covered, can. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15
open scoped Classical ENNReal
noncomputable section

/-- One control call on a clean member. -/
theorem clean_call {s : Level} {u : Ten.Input (Repair s)} {w : Counter markDelay}
    (load : u.center.healing.val = 0) (old : u.center.decaying = false)
    (dry : ¬(u.center.doomed = true ∧ s.U-2*s.Q < u.center.age.val))
    (calm : ¬anyExposed u → ¬Fourteen.higher u) (time : 1 < w.val) :
    (repairControl u w).1.val = 0 ∧ (repairControl u w).2.1 = false ∧
      w.val ≤ (repairControl u w).2.2.val+1 := by
  by_cases ex : anyExposed u
  · have idle : ¬exhausted u.center := by
      rintro ⟨_,full|late⟩
      · rw [load] at full; exact absurd full (by decide)
      exact dry late
    have m := slow_mark u w ex
    refine ⟨by rw [m.1]; exact load,?_,?_⟩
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
  refine ⟨rfl,rfl,?_⟩
  have := w.isLt
  change w.val ≤ markDelay+1
  omega

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {a t : Time}

/-- Along the actual history: for 1,549,000 dwells after a clean date a
member stays unloaded and unmarked, whatever happens to its neighbours,
unless it is covered and reads a higher load. -/
theorem clean_hold (run : MemberRun j.A x a t)
    (short : t ≤ a+((1549000:ℕ):Time)*j.s.high)
    (load : (j.fields.repair (j.h x a)).healing.val = 0)
    (old : (j.fields.repair (j.h x a)).decaying = false)
    (timer : j.fields.delay (j.h x a) = loaded markDelay)
    (dry : ∀ w ∈ Set.Icc a t, ¬((j.fields.repair (j.h x w)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h x w)).age.val))
    (calm : ∀ w r, PhysicalRead j.A x w r → r ∈ Set.Ioc a t →
      ¬anyExposed (readAt j.fields x w) → ¬Fourteen.higher (readAt j.fields x w)) :
    (j.fields.repair (j.h x t)).healing.val = 0 ∧
      (j.fields.repair (j.h x t)).decaying = false := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have ticks : g.n ≤ 2*1549000+2 := j.grid_span run g short
  have all (i : ℕ) (h : i ≤ g.n) :
      (j.fields.repair (j.h x (g.date i))).healing.val = 0 ∧
      (j.fields.repair (j.h x (g.date i))).decaying = false ∧
      markDelay ≤ (j.fields.delay (j.h x (g.date i))).val+i := by
    induction i with
    | zero =>
      rw [g.first]
      exact ⟨load,old,by rw [timer]; exact le_rfl⟩
    | succ i ih =>
      have prev := Nat.le_of_succ_le h
      obtain ⟨l,o,c⟩ := ih prev
      by_cases eq : j.h x (g.date (i+1)) = j.h x (g.date i)
      · rw [eq]; exact ⟨l,o,by omega⟩
      obtain ⟨w,hit,agree⟩ := PairGrid.active (A:=j.A) g run h eq
      have date : g.date i ∈ Set.Icc a t := ⟨(g.point prev).1,(g.point prev).2.1⟩
      have later : g.date (i+1) ∈ Set.Icc a t := ⟨(g.point h).1,(g.point h).2.1⟩
      have strict : a < g.date (i+1) :=
        g.first.symm.trans_lt (g.strict 0 (i+1) (Nat.succ_pos i) h)
      have safe := dry _ date
      have live := run.active date
      change j.h x w = j.h x (g.date i) at agree
      change (j.A.F (j.h x (g.date i))).kind.live at live
      rw [←agree] at l o c safe live
      obtain ⟨_,_,real,q⟩ := j.clearClock.update _ _ hit.called
        (by rw [j.fields.actor]; exact live) (by rw [j.fields.actor]; exact run.active later)
      rw [real ⟨atTime j.h w,x,rfl⟩] at q
      have mk : markDelay = 3200000 := rfl
      have call := clean_call (u:=readAt j.fields x w) (w:=j.fields.delay (j.h x w))
        l o safe (calm w _ hit ⟨strict,later.2⟩) (by omega)
      have mark := congrArg (fun z => (z.2.1,z.2.2.1)) q
      have fall := congrArg Prod.fst q
      change (repairControl (readAt j.fields x w) (j.fields.delay (j.h x w))).2 =
        ((j.fields.repair (j.h x (g.date (i+1)))).decaying,
          j.fields.delay (j.h x (g.date (i+1)))) at mark
      change (if _ then (0:Reach) else (j.fields.repair (j.h x w)).healing) =
        (j.fields.repair (j.h x (g.date (i+1)))).healing at fall
      rw [mark] at call
      refine ⟨?_,call.2.1,?_⟩
      · rw [←fall]
        split
        · rfl
        exact l
      have := call.2.2
      change _ ≤ (j.fields.delay (j.h x (g.date (i+1)))).val+1 at this
      omega
  have fin := all g.n le_rfl
  rw [g.last] at fin
  exact ⟨fin.1,fin.2.1⟩

end Stage
#print axioms clean_call
#print axioms Stage.clean_hold
end
end Gacs.Paper.Frontier
