module

public import Gacs.Paper.Time19.EarlyGuard

/-! The first occupation in a single column and its next switch.
No assumption on the letter displayed later at the seed date. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Lift21
open scoped Classical Control
noncomputable section

variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {t u v : Time}

theorem firstAt (seed : j.present y t) :
    ∃ u, u ≤ t ∧ switch j.h y u ∧ j.present y u ∧
      (u = 0 ∨ Ten.birth j.M.L j.h y u) := by
  have grid : discrete j.h := Nineteen.grid p.qread j.w j.n
  have ex : ∃ k : ℕ, j.present y k := by
    refine ⟨⌊t⌋₊,?_⟩
    change j.M.L.present (j.h y t) at seed
    rw [grid y t] at seed
    exact seed
  let u : Time := Nat.find ex
  have on : j.present y u := Nat.find_spec ex
  have low (r : Time) (g : j.present y r) : u ≤ r := by
    have h : j.present y ⌊r⌋₊ := by
      change j.M.L.present (j.h y r) at g
      rw [grid y r] at g
      exact g
    exact (Nat.cast_le.mpr (Nat.find_min' ex h)).trans (Nat.floor_le zero_le)
  by_cases z : u = 0
  · exact ⟨_,low _ seed,.inl z,on,.inl z⟩
  have pos : 0 < u := lt_of_le_of_ne zero_le (Ne.symm z)
  obtain ⟨a,left⟩ := Fifteen.prior_at j.A (x:=y) j.ground.regular.right
    j.ground.regular.finite pos
  have vac : ¬ j.M.L.present a := by
    intro h
    obtain ⟨r,v,f⟩ := left
    obtain ⟨q,s,d⟩ := exists_between v
    exact d.not_ge (low _ ((congrArg j.M.L.present (f q s d)).mpr h))
  have sw : switch j.h y u :=
    .inr ⟨a,left,fun eq => vac ((congrArg j.M.L.present eq).mp on)⟩
  exact ⟨_,low _ seed,sw,on,.inr ⟨on,a,left,vac⟩⟩

theorem nextAt (on : j.present y u) (guarded : Fourteen.guard j.M j.h y u true) :
    ∃ v, Seven.nextSwitch j.h y u v ∧ v ≤ u + j.M.P.upper := by
  let b := u+j.M.P.upper
  have a : ∃ v, u < v ∧ v ≤ b ∧ switch j.h y v := by
    by_contra no
    apply j.ok.2 y u .trans (by simp) (guarded u le_rfl le_self_add)
    apply Ten.long_central
    have pos := j.M.P.pos.trans_le j.M.P.ordered
    have low : u < u+2*j.M.P.upper := lt_add_of_pos_right _ (by positivity)
    have high : b ≤ u+3*j.M.P.upper :=
      add_le_add_right (le_mul_of_one_le_left' (by norm_num)) _
    exact ⟨u,b,le_rfl,⟨low,le_self_add⟩,
      ⟨low.trans_le (add_le_add_left le_self_add _),high⟩,on,le_rfl,no⟩
  let E := {v | u < v ∧ v ≤ b ∧ switch j.h y v}
  have f : E.Finite := (j.ground.regular.finite y b).subset fun _ e => e.2
  obtain ⟨v,h⟩ := a
  have ne : f.toFinset.Nonempty := ⟨v,f.mem_toFinset.mpr h⟩
  have val : f.toFinset.min' ne ∈ E := f.mem_toFinset.mp (Finset.min'_mem _ _)
  refine ⟨_,⟨val.1,val.2.2,?_⟩,val.2.1⟩
  intro r after sw
  by_contra! d
  exact d.not_ge (Finset.min'_le _ _ (f.mem_toFinset.mpr ⟨after,d.le.trans val.2.1,sw⟩))

end
end Gacs.Paper.Frontier.Time19.Chase
