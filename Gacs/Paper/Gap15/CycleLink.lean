module

public import Gacs.Paper.Gap15.Cycle

/-! §16.4 → §19.5. The real March test after arbitrary earlier Finish calls. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Turn

open MeasureTheory Eleven Twelve Thirteen Fourteen Control
open Ten (Input)
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {x : ℤ} {i : Input (Control.S s)} {m k d t : ℕ} {j : Bool}

variable {b : Bool} {y : ℤ} {v w : D s} {r : ℤ → Control.S s}

namespace Cycling

/-- The guard at a low-count ready site accepts each of
the actual old adjacent siblings, on either side of center. -/
theorem can_go (a : Cycling b x t v) (b : Cycling b y t w) (e : y = x+sign j)
    (pre : v.core.val.age.val < s.U-1)
    (low : owed (dist s x) t ≤ 65) (go : ready (dist s x) t) :
    siblings (plus v.core.val) w.core.val j := by
  refine join a.here b.here (by rw [(plus_age pre).2.1,a.site,b.site,e])
    (a.bit.trans b.bit.symm) ?_
  have k := (plus_age pre).1
  rcases adjacent_dist s e with f|f
  · refine .inl ⟨(orientation a b).mpr (by omega),?_⟩
    rw [Thirteen.layer,k,a.age,b.age,clockAt,clockAt,f]
    rw [(hot low).2.1 go]
    omega
  refine .inr ⟨(orientation b a).mpr (by omega),?_⟩
  rw [Thirteen.layer,k,a.age,b.age]
  rw [a.age,clockAt] at pre
  unfold clockAt
  have eq := ((hot low).1 (by omega)).mpr go
  rw [show dist s y = dist s x - 1 by omega,eq,after_one,ite_eq_right pre.ne]
  omega

/-- At an unready, low-count site the nearer neighbor has
the same age, so advancing would break that very link. -/
theorem cannot_go (a : Cycling b x t v) (b : Cycling b y t w)
    (closer : dist s x = dist s y+1)
    (pre : v.core.val.age.val < s.U-1)
    (low : owed (dist s x) t ≤ 65) (stop : ¬ready (dist s x) t) :
    ¬siblings (plus v.core.val) w.core.val j := by
  intro link
  have g := (Thirteen.link_facts _ _ _ link).1
  have c : Thirteen.ahead w.core.val (plus v.core.val) := (orientation b a).mpr (by omega)
  have no : ¬Thirteen.ahead (plus v.core.val) w.core.val := not_lt_of_ge (le_of_lt c)
  have e := mt ((hot low).1 (by omega)).mp stop
  rw [show dist s x - 1 = dist s y by omega] at e
  have l := layer_at (dist s y) t
  have f := (plus_age pre).1
  simp only [consistentTime,common,straddle,no,c,Thirteen.layer,cutPair,
    false_and,true_and,false_or,f,a.age,b.age] at g
  unfold clockAt at g
  have large := Fifteen.long_age s
  have starts : laps (dist s x) t = 0 := by unfold laps; unfold ready at stop; omega
  have h : laps (dist s y) t = 0 := by rw [closer] at starts e; omega
  rw [starts,h,Nat.zero_mod] at g
  omega


/-- Every interior pair is linked and the only exceptions
are the legitimately protected outer addresses. -/
theorem ordered (ok : rowAt b r t) (x : ℤ) : Quiet (triple r x) := by
  refine ⟨(ok x).here,(ok x).cold,fun j => (ok _).here,fun j => (ok _).cold,fun j => (ok _).live,?_,
    fun j => owed_firm (ok x).phase ((ok x).deep j)⟩
  intro j
  have place : (cells (triple r x)).center.addr.val = seat s x := (ok x).site
  have w := inside s x
  by_cases e : 0 ≤ seat s x+sign j ∧ seat s x+sign j < (s.Q:ℤ)
  · exact .inl ⟨rfl,neighbors (ok x) (ok _) (inside s x) (inside s _) (interior e.1 e.2)⟩
  right
  rw [endCell,index,place,Int.emod_eq_of_lt w.1 w.2]
  cases j <;> simp [endAddr,sign] at e ⊢ <;> omega

/-- The address of the physical neighbor at any paired
port must be the correct signed displacement, even at a cut. -/
theorem within (ok : rowAt b r t)
    (h : siblings (cells (triple r x)).center ((cells (triple r x)).side j) j) :
    seat s (x+sign j) = seat s x + sign j := by
  have l : (cells (triple r x)).center.addr.val = seat s x := (ok x).site
  have m : ((cells (triple r x)).side j).addr.val = seat s (x+sign j) := (ok _).site
  rw [←l,←m]
  rcases h.2.2.1 with e|e
  · exact e.2.1
  have left := inside s x
  have right := inside s (x+sign j)
  have q := e.1
  rw [index,index,l,m,Int.emod_eq_of_lt left.1 left.2,Int.emod_eq_of_lt right.1 right.2] at q
  rwa [l,m]

/-- The actual low-half guard on the complete triple has
the phase used in the synchronous clock formula. -/
theorem eligible (ok : rowAt b r t) (x : ℤ)
    (before : (r x).2.core.val.age.val < s.U-1)
    (h : owed (dist s (seat s x)) t ≤ 65) :
    mayMarch (cells (triple r x)) ↔ ready (dist s (seat s x)) t := by
  constructor
  · intro g
    by_contra z
    have p : 0 < dist s (seat s x) :=
      Nat.pos_of_ne_zero (mt (hot h).2.2 z)
    obtain ⟨j,loc,e⟩ := nearer p
    exact cannot_go (j:=j) (ok x) (ok _) e before h z
      ((g.2.2 j rfl (neighbors (ok x) (ok _) (inside s x) (inside s _) loc)).resolve_right
        (fun permit => permit.2.2.1 (ok (x+sign j)).here))
  intro good
  exact ⟨(ok x).cold,before,fun _ _ link =>
    Or.inl (can_go (ok x) (ok _) (within ok link) before h good)⟩

end Cycling

end
end Gacs.Paper.Seventeen.Turn
