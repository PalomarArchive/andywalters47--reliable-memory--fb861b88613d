module

public import Gacs.Paper.S10.FirstLevel
public import Gacs.Paper.S10.Recenter

/-! Example 10.17, control of switching dates and every
nonvacant dwell in a direct clean window. All dates a ≥ 0
are allowed, including nonrational dates. -/

@[expose] public section

namespace Gacs.Paper.Ten

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open Seven (Paths MarkedRule Det Rand attach timeMark fair)
open Gacs.Strong (Word Triple Table line localRow)
variable {q : ℕ}


open Seven (attempt)
variable {Tr : MarkedRule q} {w : Paths (q+1)} {n : ℕ} {x y : ℤ} {a u v : Time}
  {j : Bool}

/-- All times from the anchor to the right endpoint
are active in the bottom application. -/
theorem active_after (l : a ≤ u) (r : u ≤ a+3) : active 1 a u :=
  ⟨l.trans_lt (lt_add_of_pos_right _ (by norm_num)),by simpa using r⟩

/-- Any date between two active dates lies in the window. -/
theorem active_between {r : Time} (l : active 1 a u) (h : active 1 a v)
    (b : u ≤ r) (c : r ≤ v) : active 1 a r :=
  ⟨l.1.trans_le (add_le_add_left b _),c.trans h.2⟩

/-- The first recorded date lies in [a,a+1]. -/
theorem first_range (a : Time) :
    a ≤ (attempt a:Time) ∧ (attempt a:Time) ≤ a+1 := by
  by_cases z : a = 0
  · simp [attempt,z]
  · simp only [attempt,ite_eq_right z,Nat.cast_succ]
    exact ⟨(Nat.lt_floor_add_one _).le,add_le_add_left (Nat.floor_le zero_le) _⟩

/-- Both grid dates used in the computation test lie
in the robust time interval, with an extra unit to spare. -/
theorem attempt_range (a : Time) :
    active 1 a (attempt a) ∧ active 1 a ((attempt a:Time)+1) ∧
    (attempt a:Time)+1 ≤ a+2 := by
  obtain ⟨l,h⟩ := first_range a
  have d : (attempt a:Time)+1 ≤ a+2 :=
    (add_le_add_left h 1).trans_eq (by ring)
  exact ⟨active_after l (h.trans (add_le_add_right (by norm_num) _)),
    active_after (l.trans le_self_add) (d.trans (add_le_add_right (by norm_num) _)),d⟩

variable (m : timeMark Tr) (f : clear (base q) 1 1 (mark Tr w) x a j)

include f

/-- At any positive grid date in a clean window the bottom
transition gives the prescribed deterministic field exactly. -/
theorem correct (p : y ∈ I 1 x j) (t : active 1 a ((n:Time)+1)) :
    Det (w (n+1) y) = Tr (localRow line w n y) := by
  have k := f.good p t
  rw [mark,hold,← Nat.cast_succ,Nat.floor_natCast] at k
  exact Classical.byContradiction fun d => k ((row_bad ..).mpr d)

/-- A cleared update really is a switching time, on the
marked paths as well as the original ones. -/
theorem changed (p : y ∈ I 1 x j) (t : active 1 a ((n:Time)+1))
    (marking : timeMark Tr) : rows Tr w (n+1) y ≠ rows Tr w n y := by
  intro eq
  have e := congrArg Prod.fst eq
  rw [keep,keep] at e
  exact Seven.marked_change marking (correct f p t) e

include m

/-- The actual pair of robust switching dates is the
prescribed grid pair, even at the zero anchor. -/
theorem base_dates : dates12 (base q) one (mark Tr w) x a
    (attempt a) ((attempt a:Time)+1) := by
  obtain ⟨first,second,d⟩ := attempt_range a
  have p := center_in (by decide : 0 < 1) x j
  have k := Seven.grid_pair (rows Tr w) (x := x) (a := a) (fun ne =>
    changed f p (by simpa only [attempt,ite_eq_right ne,Nat.cast_succ] using first) m)
    (changed f p second m)
  simp only [dates12,base_initial,and_true,one,mul_one]
  exact ⟨k.1,f.good p first,k.2,d⟩

/-- These dates are unique among all real dates satisfying
the robust pair definition in this window. -/
theorem actual_dates (d : dates12 (base q) one (mark Tr w) x a u v) :
    u = attempt a ∧ v = (attempt a:Time)+1 :=
  Seven.pair_unique (dates_primitive (base q) one (mark Tr w) x a (base_initial Tr w x) d)
    (dates_primitive (base q) one (mark Tr w) x a (base_initial Tr w x) (base_dates m f))

/-- On every site in the clean interval the dwell duration
satisfies both bounds, including the test for an ongoing dwell. -/
theorem base_dwell (p : y ∈ I 1 x j) :
    ¬(short (base q) one (mark Tr w) y a ∨ long (base q) one (mark Tr w) y a) := by
  rintro (⟨u,v,h,d⟩ | ⟨u,v,_,h,g,_,d,k⟩)
  · exact d.not_ge (Seven.grid_gap (rows Tr w) (pair_start h).2 h.2.2.1.2.1 h.2.2.1.1)
  · have b : u < (⌊u⌋₊:Time)+1 := Nat.lt_floor_add_one _
    have c : (⌊u⌋₊:Time)+1 ≤ v := (add_le_add_left (Nat.floor_le zero_le) 1).trans d
    exact k ⟨_,b,c,(Seven.grid_switch _ _ _).mpr
      (changed f p (active_between h g b.le c) m)⟩

end
end Gacs.Paper.Ten
