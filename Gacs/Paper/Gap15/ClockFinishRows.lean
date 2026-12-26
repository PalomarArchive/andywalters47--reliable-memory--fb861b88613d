module

public import Gacs.Paper.Gap15.ClockFinishDates

/-! G · §16.4 → §20.2. The first change of bands has a high predecessor. The last change has a young row that remains young through the two-dwell test, even if earlier motions included reversals. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}


namespace FinishSpan
variable {j : Stage p e} (fs : j.FinishSpan o a b k)

theorem one_band (space : 3*newRange s ≤ s.U) (row : Nineteen.cohort r h o v)
    (even : (∀ i < s.Q, ¬newClock s (stateRow r h o v i).age) ∨
            (∀ i < s.Q, newClock s (stateRow r h o v i).age)) :
    members r h o v := by
  refine ⟨row.1,⟨row.1.1,?_⟩,row.2⟩
  intro i g
  have m := (row.1.1.2 i g).2.2.1
  rcases m with a|a
  · exact a.1
  have cross := a.crossing
  have q := (stages s).1
  have ni : i < s.Q := by omega
  exfalso
  rcases even with hi|lo
  · have x := hi i ni
    have y := hi _ g
    unfold newClock newRange straddle cutPair at *
    omega
  have x := lo i ni
  have y := lo _ g
  unfold newClock newRange straddle cutPair at *
  omega

include fs

theorem terminal :
    ∃ u, b ≤ u ∧ u ≤ latestCut j.s b ∧ members j.r j.h o u ∧ highRow j.r j.h o u ∧
      ∀ i < j.s.Q, ¬youngAt j o u i := by
  obtain ⟨u,v,bu,uv,bv,all,_,i,on,late⟩ := fs.first
  have vu := (uv.le.trans bv).trans (le_self_add.trans (by_cut j.s b).2)
  have m := one_band (split_room _ fs.room) (fs.stays u ⟨bu,vu⟩) (.inl all)
  refine ⟨u,bu,uv.le.trans bv,m,?_,all⟩
  have q := (stages j.s).1
  have c : j.s.Q / 2 < j.s.Q := by omega
  have near := pitch_distance (n:=j.s.Q/2) m.2.1 c i on (by omega) (by omega)
  change 4*j.s.U ≤ 4*(stateRow j.r j.h o u (j.s.Q/2)).age.val + 3*j.s.Q
  omega

set_option exponentiation.threshold 6000 in
set_option maxRecDepth 4000 in
theorem juvenile :
    ∃ u, b ≤ u ∧ u ≤ latestCut j.s b ∧
      (∀ w ∈ Set.Icc u (splitEnd j.s b), ∀ i < j.s.Q, youngAt j o w i) ∧
      ∀ w ∈ Set.Icc u (u+900000000004*j.s.high), members j.r j.h o w ∧ lowRow j.r j.h o w := by
  obtain ⟨u,bu,ub,all,i,on,zero⟩ := fs.last
  have lim := (add_le_add_left ub _).trans (by_cut j.s b).2
  have hi := split_room _ fs.room
  have mem (w : Time) (l : u ≤ w) (h : w ≤ splitEnd j.s b) :=
    one_band hi (fs.stays w ⟨bu.trans l,h⟩) (.inr (all w ⟨l,h⟩))
  have q : 10000000000000000 ≤ j.s.Q := by
    have r : 10000000000000000 ≤ j.s.plan.R :=
      (by decide : 10000000000000000 ≤ Lift21.wideEnough).trans fs.room
    exact r.trans
      (Nat.le_of_dvd (by have := (stages j.s).1; omega) (dvd_pow_self _ (by omega : j.s.n+2 ≠ 0)))
  have c : j.s.Q / 2 < j.s.Q := by omega
  have m := mem _ le_rfl (le_self_add.trans lim)
  have near := pitch_distance (n:=j.s.Q/2) m.2.1 on _ c (by omega) (by omega)
  refine ⟨u,bu,ub,all,?_⟩
  intro w d
  have h := d.2.trans lim
  refine ⟨mem w d.1 h,?_⟩
  have age := j.body_drift (fs.body c bu d.1 h) (n:=900000000004)
    (by simpa only [Nat.cast_ofNat] using d.2) (by
      intro t ht
      have f := all t ⟨ht.1,ht.2.trans h⟩ _ c
      change (stateRow j.r j.h o t (j.s.Q/2)).age.val < newRange j.s at f
      change (stateRow j.r j.h o t (j.s.Q/2)).age.val < j.s.U-1
      unfold newRange at hi f
      omega)
  change (stateRow j.r j.h o w (j.s.Q/2)).age.val ≤
    (stateRow j.r j.h o u (j.s.Q/2)).age.val + _ + _ at age
  change 4*(stateRow j.r j.h o w (j.s.Q/2)).age.val ≤ 3*j.s.Q
  omega

end FinishSpan


end Stage

end
end Gacs.Paper.Frontier
