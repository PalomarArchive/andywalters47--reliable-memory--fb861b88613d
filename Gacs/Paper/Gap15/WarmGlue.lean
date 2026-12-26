module

public import Gacs.Paper.Gap15.Warm

/-! G → §15.17. Two dwells of joint history suffice. No special opening observation or synchronization is assumed. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {X Y : ℕ → Marked s} {r : Bool}
    {u v : ℤ} {D : ℕ → Time} {n i k : ℕ} {H : Time}

/-- At the final change the read is inside the last upper dwell.
Every intervening move across that read therefore used an
observation strictly inside the two-dwell history. -/
theorem Warm.now {r' : Bool} (a : Warm X Y r D H n) (b : Warm Y X r' D H n)
    (p : represents (X 0).toCell u) (q : represents (Y 0).toCell v)
    (inc : Monotone D) (e : k < n) (last : D 0 + 2*H ≤ D (k+1))
    (joint : ∀ i ≤ k, linked (liftedLevel X u i) (liftedLevel Y v i)) :
    linked (liftedLevel X u (k+1)) (liftedLevel Y v k) ∧
      sameSign (motion (liftedLevel X u) k) (motion (liftedLevel Y v) k) := by
  rw [two_mul,← add_assoc] at last
  apply still_step _ joint
  intro c
  obtain ⟨i,ik,when₀,held,linked₀,px⟩ := a.paid p q e (le_self_add.trans last) c joint
  have late : D 0+H ≤ D (i+1) := le_of_add_le_add_right (last.trans when₀.le)
  refine ⟨i,ik,held,fun _ => linked₀,?_⟩
  intro m l h
  by_cases same : liftedLevel Y v (m+1) = liftedLevel Y v m
  · unfold motion sameSign
    omega
  obtain ⟨z,w,_,_,_,py⟩ := b.paid q p (h.trans_lt e)
    (late.trans (inc (Nat.succ_le_succ l))) same
    (fun g d => reverse_link (joint g (d.trans h)))
  exact compatible px py (w.trans h) l

/-- In the absence of a death, an established member edge cannot
break on the last switch, even when both endpoints write at once,
one has already crossed Finish, or their observations are staggered. -/
theorem Warm.glue (a : Warm X Y r D H n) (b : Warm Y X (!r) D H n)
    (inc : Monotone D) (last : D 0 + 2*H ≤ D n)
    (start : siblings (X 0).toCell (Y 0).toCell r)
    (before : ∀ i < n, siblings (X i).toCell (Y i).toCell r) :
    siblings (X n).toCell (Y n).toCell r := by
  cases n with
  | zero => exact start
  | succ k =>
    let α : ℤ := (X 0).age.val
    have p : represents (X 0).toCell α := by simp [represents,α]
    have q := project p (Y 0).toCell
    let β := α+offset (X 0).age (Y 0).age
    have d : |β-α| ≤ 1 := by
      simp only [β,add_sub_cancel_left]
      exact Fifteen.sibling_offset start
    have all (i) (l : i ≤ k) : linked (liftedLevel X α i) (liftedLevel Y β i) :=
      a.prefix b p q d (Nat.le_succ_of_le l) (fun h m => before h (Nat.lt_succ_of_le (m.trans l)))
    have left := a.now b p q inc (k:=k) (Nat.lt_succ_self _) last all
    have right := (b.now a q p inc (k:=k) (Nat.lt_succ_self _) last
      (fun h m => reverse_link (all h m))).1
    have both : linked (liftedLevel X α (k+1)) (liftedLevel Y β (k+1)) := by
      have old := all k le_rfl
      change linked (liftedLevel X α (k+1)) (liftedLevel Y β k) ∧
        sameSign (motion (liftedLevel X α) k) (motion (liftedLevel Y β) k) at left
      change linked (liftedLevel Y β (k+1)) (liftedLevel X α k) at right
      unfold linked sameSign motion at left
      unfold linked at right old ⊢
      omega
    exact adjacent (a.neighbors _ le_rfl) (residue p _) (residue q _) both

end
end Gacs.Paper.Seventeen
