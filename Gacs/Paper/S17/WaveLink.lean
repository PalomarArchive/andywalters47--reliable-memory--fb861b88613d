module

public import Gacs.Paper.S17.WaveWrite

/-! 17.2 → actual MayMarch guards. Show every adjacent legal member pair in the synchronous profile is linked, and determine which age increment leaves its neighbor linked. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Turn

open MeasureTheory Eleven Twelve Thirteen Fourteen Control
open Ten (Input)
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {x : ℤ} {i : Input (Control.S s)} {m k d t : ℕ} {j : Bool}

variable {y : ℤ} {v w : D s}

/-- Distances of neighboring member addresses differ by one. -/
theorem adjacent_dist (s : Level) (e : y = x+sign j) :
    dist s y = dist s x+1 ∨ dist s x = dist s y+1 := by
  unfold dist
  cases j <;> simp [sign] at e <;> omega

/-- Direction of an ordinary sibling relation in the profile. -/
theorem orientation (a : Good x t v) (b : Good y t w) :
    Thirteen.ahead v.core.val w.core.val ↔ dist s x < dist s y := by
  rw [Thirteen.ahead,centerDist,centerDist,a.site,b.site]
  unfold dist
  rw [abs_eq_max_neg,abs_eq_max_neg]
  omega

/-- Ordinary member pairs need only the directed age bounds
once addresses and colors have been checked. -/
theorem join {A B : Cell s}
    (m : A.kind = .member) (n : B.kind = .member)
    (pos : B.addr.val = A.addr.val + sign j) (color : A.color = B.color)
    (link : common A B) : siblings A B j := by
  rw [siblings,gAgree]
  exact ⟨by rw [m]; trivial,by rw [n]; trivial,
    Or.inl ⟨link,pos,by simp [m,n],by simp [growthLink,m,n],by simp [growthLink,m,n]⟩,
    color,fun k => by simp [m] at k⟩

/-- All old links in the colony, in particular those of the
center, remain ordinary siblings right up to the first cut. -/
theorem adjacent_old (a : Good x t v) (b : Good y t w) (e : y = x+sign j) :
    siblings v.core.val w.core.val j := by
  refine join a.here b.here (by rw [a.site,b.site,e]) (a.bit.trans b.bit.symm) ?_
  rcases adjacent_dist s e with f|f
  · refine .inl ⟨(orientation a b).mpr (by omega),?_⟩
    rw [Thirteen.layer,a.age,b.age,f]
    have ⟨l,r⟩ := layer_at (dist s x) t
    unfold since
    omega
  refine .inr ⟨(orientation b a).mpr (by omega),?_⟩
  rw [Thirteen.layer,a.age,b.age,f]
  have ⟨l,r⟩ := layer_at (dist s y) t
  unfold since
  omega

/-- The guard at a low-count ready site accepts each of
the actual old adjacent siblings, on either side of center. -/
theorem can_go (a : Good x t v) (b : Good y t w) (e : y = x+sign j)
    (pre : v.core.val.age.val < s.U-1)
    (low : owed (dist s x) t ≤ 65) (go : ready (dist s x) t) :
    siblings (plus v.core.val) w.core.val j := by
  refine join a.here b.here (by rw [(plus_age pre).2.1,a.site,b.site,e])
    (a.bit.trans b.bit.symm) ?_
  have k := (plus_age pre).1
  rcases adjacent_dist s e with f|f
  · refine .inl ⟨(orientation a b).mpr (by omega),?_⟩
    rw [Thirteen.layer,k,a.age,b.age,f]
    unfold since
    rw [(hot low).2.1 go]
    omega
  refine .inr ⟨(orientation b a).mpr (by omega),?_⟩
  rw [Thirteen.layer,k,a.age,b.age]
  unfold since
  have eq := ((hot low).1 (by omega)).mpr go
  rw [show dist s y = dist s x - 1 by omega,eq]
  omega

/-- At an unready, low-count site the nearer neighbor has
the same age, so advancing would break that very link. -/
theorem cannot_go (a : Good x t v) (b : Good y t w)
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
  unfold since at g
  have large := Fifteen.long_age s
  rw [closer] at g e
  omega

end
end Gacs.Paper.Seventeen.Turn
