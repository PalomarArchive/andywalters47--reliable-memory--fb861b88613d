module

public import Gacs.Paper.Gap15.WarmGlue
public import Gacs.Paper.S17.Carry

/-! G → §15.16. Align the modular age lifts at an arbitrary first contact, including across a cut. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {X Y : ℕ → Marked s} {r : Bool}
    {u v : ℤ} {D : ℕ → Time} {n i k : ℕ} {H : Time}

variable {m h : ℕ}

/-- Set the zero-time representative by working backward from
the demanded representative at the actual meeting. -/
theorem lift_at (p : represents (X k).toCell u) :
    ∃ w, represents (X 0).toCell w ∧ unroll X w k = u := by
  induction k generalizing u with
  | zero => exact ⟨u,p,rfl⟩
  | succ k ih =>
    let z : ℤ := (X 0).age.val
    have init : represents (X 0).toCell z := by simp [z,represents]
    have after := residue init (k+1)
    have earlier := residue init k
    have back : represents (X k).toCell (u-offset (X k).age (X (k+1)).age) := by
      unfold represents at p after earlier ⊢
      rw [unroll,Int.cast_add] at after
      rw [Int.cast_sub,p,←after,add_sub_cancel_right,earlier]
    obtain ⟨w,d,e⟩ := ih back
    exact ⟨w,d,by rw [unroll,e,sub_add_cancel]⟩

theorem meeting_lifts (e : Matched (X k).toCell (Y k).toCell r)
    (joint : siblings (X k).toCell (Y k).toCell r) :
    ∃ u v, represents (X 0).toCell u ∧ represents (Y 0).toCell v ∧
      linked (liftedLevel X u k) (liftedLevel Y v k) := by
  let α : ℤ := (X k).age.val
  have x : represents (X k).toCell α := by simp [represents,α]
  have y := project x (Y k).toCell
  have h := abs_le.mp (Fifteen.sibling_offset joint)
  have w := Fifteen.long_age s
  have link := joined_height e x y (by omega) (by omega) joint
  obtain ⟨u,p,q⟩ := lift_at x
  obtain ⟨v,l,m⟩ := lift_at y
  refine ⟨u,v,p,l,?_⟩
  unfold liftedLevel levels
  rw [q,m]
  exact link

/-- Physical height pointers can move by at most two per date
even when the corresponding observation predates the grid. -/
theorem Warm.speed (a : Warm X Y r D H n) (h : k < n) :
    -2 ≤ motion (liftedLevel X u) k ∧ motion (liftedLevel X u) k ≤ 2 := by
  have z := abs_le.mp (a.unit k h)
  simp only [motion,liftedLevel,levels,height,centerDist,unroll,a.fixed k h]
  omega

/-- An order outstanding across the meeting has room for at
most one intervening peer write strictly before the meeting. -/
theorem Warm.lag (a : Warm X Y r D H n) (h : k < n) (l : i ≤ k) (w : k ≤ i+1) :
    liftedLevel X u k - 2 ≤ liftedLevel X u i ∧
      liftedLevel X u i ≤ liftedLevel X u k + 2 := by
  rcases l.eq_or_lt with rfl|z
  · omega
  have b := a.speed (u:=u) (z.trans h)
  have e : k = i+1 := by omega
  unfold motion at b
  rw [e]
  omega

end
end Gacs.Paper.Seventeen
