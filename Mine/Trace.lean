module

public import Mine.Target

/-! Local blame gives tracing. Give each repeat loss the width of the linked block it dies in. Its cause
is a loss at most 310 upper dwells earlier, of a pitch that was linked to that block, so the earlier
block is strictly wider. A cut-off island can be blamed from either side, so no fixed direction is
assumed. Widths stay at most 21, so every chain is short and ends at a first loss, or at an exhausted
chain that lies within 20,000 upper dwells of one. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {v : Time} {e : j.RecoveryWindow}

/-- The machine facts still needed about repeat losses, one loss at a time. `G n k w` says that pitch
k was lost at w out of a linked block of n pitches of the opening. -/
structure LocalBlame (e : j.RecoveryWindow) (r : Rims j.s) (v : Time)
    (G : ℕ → ℕ → Time → Prop) (E : ℕ → Time → Prop) : Prop where
  cover : ∀ k, r.L ≤ k → k < r.R → ∀ w ≤ slot j v 1100, lossAt j e.y k (slot j v 0) w →
    firstAt j e.y k (slot j v 0) w ∨ (∃ n, G n k w) ∨ E k w
  size : ∀ n k w, G n k w → 1 ≤ n ∧ n ≤ 21
  step : ∀ n k w, G n k w → ∃ k' w', r.L ≤ k' ∧ k' < r.R ∧ w' ≤ w ∧ w ≤ w'+310*j.s.high ∧
    (firstAt j e.y k' (slot j v 0) w' ∨ (∃ m > n, G m k' w') ∨ E k' w')
  spent : ∀ k, r.L ≤ k → k < r.R → ∀ w, E k w → ∃ k' w', r.L ≤ k' ∧ k' < r.R ∧
    firstAt j e.y k' (slot j v 0) w' ∧ w' ≤ w+20000*j.s.high ∧ w ≤ w'+20000*j.s.high

theorem LocalBlame.follow {r : Rims j.s} {G E} (b : e.LocalBlame r v G E) (f : ℕ) :
    ∀ n k w, 22 ≤ n+f → G n k w →
    ∃ k' w', r.L ≤ k' ∧ k' < r.R ∧ w' ≤ w ∧ w ≤ w'+(f:Time)*(310*j.s.high) ∧
      (firstAt j e.y k' (slot j v 0) w' ∨ E k' w') := by
  induction f with
  | zero =>
    intro n k w fuel g
    have := (b.size n k w g).2
    omega
  | succ f ih =>
    intro n k w fuel g
    obtain ⟨k',w',lo,hi,early,late,out⟩ := b.step n k w g
    have grow : w'+310*j.s.high ≤ w'+((f+1:ℕ):Time)*(310*j.s.high) := by
      rw [Nat.cast_succ,add_mul,one_mul]
      exact add_le_add_right le_add_self _
    rcases out with o|⟨m,more,o⟩|o
    · exact ⟨k',w',lo,hi,early,late.trans grow,.inl o⟩
    · obtain ⟨q,z,a,c,zw,wz,o⟩ := ih m k' w' (by omega) o
      refine ⟨q,z,a,c,zw.trans early,late.trans ((add_le_add_left wz _).trans (le_of_eq ?_)),o⟩
      push_cast
      ring
    exact ⟨k',w',lo,hi,early,late.trans grow,.inr o⟩

theorem LocalBlame.traced {r : Rims j.s} {G E} (b : e.LocalBlame r v G E) : e.Traced r v := by
  have near {a c : ℕ} (le : a ≤ c) : (a:Time)*j.s.high ≤ (c:Time)*j.s.high :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast le) zero_le
  have spent (k) (lk : r.L ≤ k) (kr : k < r.R) (z w : Time) (zw : z ≤ w)
      (wz : w ≤ z+((21:ℕ):Time)*(310*j.s.high)) (o : E k z) :
      ∃ k', r.L ≤ k' ∧ k' < r.R ∧ ∃ w', firstAt j e.y k' (slot j v 0) w' ∧
        w' ≤ w+27000*j.s.high ∧ w ≤ w'+27000*j.s.high := by
    obtain ⟨k',w',lo,hi,one,a,c⟩ := b.spent k lk kr z o
    refine ⟨k',lo,hi,w',one,a.trans (add_le_add zw ?_),wz.trans
      ((add_le_add_left c _).trans ?_)⟩
    · simpa using near (a:=20000) (c:=27000) (by norm_num)
    rw [add_assoc]
    refine add_le_add_right ?_ _
    have := near (a:=20000+21*310) (c:=27000) (by norm_num)
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by norm_num)))
    push_cast
    ring
  intro k lk kr w last loss
  rcases b.cover k lk kr w last loss with o|⟨n,g⟩|o
  · exact ⟨k,lk,kr,w,o,le_self_add,le_self_add⟩
  · obtain ⟨m,z,a,c,zw,wz,o⟩ := b.follow 21 n k w (by have := (b.size n k w g).1; omega) g
    rcases o with o|o
    · refine ⟨m,a,c,z,o,zw.trans le_self_add,wz.trans (add_le_add_right ?_ _)⟩
      refine le_trans (le_of_eq ?_) ((near (a:=21*310) (c:=27000) (by norm_num)).trans
        (le_of_eq (by norm_num)))
      push_cast
      ring
    exact spent m a c z w zw wz o
  exact spent k lk kr w w le_rfl le_self_add o
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.LocalBlame.traced
