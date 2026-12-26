module

public import Gacs.Paper.Gap15.EarlyStamp

/-! G → F. D4.16 and §19.5. Two conflicting full stamps are impossible under the guarded observation. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {i k : ℕ}

/-- The first and last pitches are so far apart that a single
island leaves at least one full startup cone protected. -/
theorem OneIsland.early {e : Overlap r h} (one : OneIsland e) :
    ∃ i < s.Q, deepPast s L h (Nineteen.place s e.left i) e.old := by
  have big := reach_modulus s
  have lo : 0 < s.Q := by omega
  have hi : s.Q-1 < s.Q := by omega
  by_contra! lack
  have m := lack 0 lo
  have n := lack _ hi
  unfold deepPast at m n
  push Not at m n
  obtain ⟨w,h₀,t,rw,vw,hw⟩ := m
  obtain ⟨z,h₁,u,rz,vz,hz⟩ := n
  have narrow := (one.close w t z u (Or.inl ⟨test_margin _ lo h₀,rw,vw⟩) hw
    (Or.inl ⟨test_margin _ hi h₁,rz,vz⟩) hz).1
  have bound : 44100*(s.B:ℤ) ≤ (s.Q:ℤ)*s.B := by exact_mod_cast Nat.mul_le_mul_right s.B big
  have pos := (limits s).2.1
  unfold Restore.near at narrow
  simp only [Nineteen.place,Nat.cast_zero,zero_mul,add_zero,(limits s).1,Nat.cast_mul,
    Nat.cast_sub (show 1 ≤ s.Q by omega),Nat.cast_one,sub_mul,one_mul,abs_eq_max_neg] at h₀ h₁
  omega

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- At every date the two independent stamps cannot coexist.
The false case of a proposed handover is discharged before any
assumption about repair completion or a subsequent stamp. -/
theorem no_overlap (room : Lift21.wideEnough ≤ p.plan.R)
    (init : j.startBirth) (e : Overlap j.r j.h) : False := by
  obtain ⟨x,a,core⟩ := e.extractCore
  have f := Stage.paid room j
  rcases le_total (300000000002*j.s.high) e.old with late|early
  · by_cases dry : Ten.clear j.L.L j.s.next.B j.s.next.high j.h x a false
    · exact j.dry_impossible f e core dry
        ((mul_le_mul_of_nonneg_right (by norm_num : (15000127924:Time) ≤ 300000000002) zero_le).trans late)
    exact j.wet f e core dry late
  have clear : ∃ i < j.s.Q, deepPast j.s j.L j.h (Nineteen.place j.s e.left i) e.old := by
    by_cases dry : Ten.clear j.L.L j.s.next.B j.s.next.high j.h x a false
    · obtain ⟨i,ix,k,ky,near⟩ := crossing_pair e.apart e.distance
      exact ⟨i,ix,(e.deep f core dry ix ky near).1⟩
    exact (e.one_island f core dry).early
  obtain ⟨i,k,good⟩ := clear
  have big : 400000000 ≤ p.plan.R := by
    apply le_trans _ room
    set_option exponentiation.threshold 6000 in
      set_option maxRecDepth 3000 in
        decide
  exact j.early_stamp init big e.earlierRow.2.2 k good early

/-- The actual handover consumed by transparent, on every
stage. The remaining initialization input is shared with §21.3. -/
theorem guarded_handover (room : Lift21.wideEnough ≤ p.plan.R)
    (init : j.startBirth) : handover j.r j.h := by
  intro x y xy close v t a l m b q q' i k w w' watch
  exact (j.no_overlap room init ⟨x,y,v,t,a,xy,close,l,m,b,q,q',i,k,w,w',watch⟩).elim

end Stage

end
end Gacs.Paper.Frontier
