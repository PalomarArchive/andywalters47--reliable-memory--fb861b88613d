module

public import Cont.Rootcalm

/-! **An old arm does not stand long.** The row beside it settles, is at rest for the arm (`root_calm`), and then the arm comes to its last age. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m w₀ b m₀ : ℕ} {b₀ : Bool} {lo : Time}

/-- **At rest within a dry strip.** -/
theorem Clean.tired_dry (C : Clean j z a N) (A : armSites j z a N) (dry : j.rimClear z lo (date a N)) (l : lo+j.s.high < date a 0)
    (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q) (no : ∀ h ≤ N, ¬hot j z a h) (long : 102000000000*(j.s.Q*highN j.s) ≤ N)
    (arm : ∀ m n, n ≤ N → Ext.aboveAt j (endOf j z b₀) b₀ (growAt j.s-j.s.Q) a m n →
      j.s.U ≤ Ext.ageAt j (endOf j z b₀) b₀ a m n+13000*j.s.Q) :
    ∃ e, highN j.s ≤ e ∧ e+freeN j ≤ N ∧ ∀ n, e ≤ n → n ≤ e+freeN j → restful j z a n := by
  have H := highN_pos j
  have two := two_le j
  have wu : warmup j = 50*highN j.s := rfl
  have hq := Nat.mul_le_mul_right (highN j.s) wide
  obtain ⟨E,hE⟩ : ∃ E, E = j.s.Q*(266*highN j.s) := ⟨_,rfl⟩
  have hE' : E = 266*(j.s.Q*highN j.s) := by rw [hE]; ring
  have sk : Window.seekN j = 98000000000*(j.s.Q*highN j.s) := rfl
  have rs : restN j = 800000000*(j.s.Q*highN j.s) := rfl
  have fs : freeN j = 2000000*(j.s.Q*highN j.s) := rfl
  have cs : cutN j = 1000000000*(j.s.Q*highN j.s) := rfl
  have hs : healN j = 8151000000000*highN j.s := rfl
  have hc := heal_cut (j := j) wide
  have ts := two_size (j := j) wide
  -- the window from one upper dwell on
  obtain ⟨M,hM⟩ : ∃ M, N = highN j.s+(warmup j+M) := ⟨N-highN j.s-warmup j,by omega⟩
  have W : Window j z (a+highN j.s) (warmup j+M) := (C.dry (m := highN j.s) (n := warmup j+M) le_rfl hM.ge fun i _ y => no i (by omega)).window
  have R' : Rowsites j z (a+highN j.s) (warmup j+M) := (C.part (m := highN j.s) (n := warmup j+M) hM.ge).rowsites
  have A' : armSites j z (a+highN j.s) (warmup j+M) := by
    have := A.shift (r := highN j.s) (by omega)
    rwa [show N-highN j.s = warmup j+M by omega] at this
  have eN : date (a+highN j.s) (warmup j+M) = date a N := by rw [SteadyBirth.date_shift,hM]
  have T : Thaws j z (a+highN j.s) (warmup j+M) := thaws_of (lo := lo) (by rw [eN]; exact dry) (l.trans_le (by
    rw [SteadyBirth.date_shift]; exact date_le.mpr (by omega)))
  have back {n : ℕ} (h : restful j z (a+highN j.s) n) : restful j z a (highN j.s+n) := by
    unfold restful rowAge at h ⊢
    simpa only [SteadyBirth.date_shift] using h
  have arm' : ∀ m n, n ≤ warmup j+M → Ext.aboveAt j (endOf j z b₀) b₀ (growAt j.s-j.s.Q) (a+highN j.s) m n →
      j.s.U ≤ Ext.ageAt j (endOf j z b₀) b₀ (a+highN j.s) m n+13000*j.s.Q := fun m n nN h => by
    have := arm m (highN j.s+n) (by omega)
    unfold Ext.aboveAt Ext.onAt Ext.ageAt at this h
    unfold Ext.ageAt
    simp only [SteadyBirth.date_shift] at h ⊢
    exact this h
  suffices h : ∃ e, e+freeN j ≤ warmup j+M ∧ ∀ n, e ≤ n → n ≤ e+freeN j → restful j z (a+highN j.s) n by
    obtain ⟨e,x,h⟩ := h
    refine ⟨highN j.s+e,by omega,by omega,fun n x y => ?_⟩
    obtain ⟨n,rfl⟩ : ∃ r, n = highN j.s+r := ⟨n-highN j.s,by omega⟩
    exact back (h n (by omega) (by omega))
  -- a long whole stretch, or bare
  obtain ⟨M',hM'⟩ : ∃ M', N = (E+2*highN j.s)+(warmup j+M') := ⟨N-(E+2*highN j.s)-warmup j,by omega⟩
  obtain ⟨q,q1,q2,q3,h⟩ := (C.dry (m := E+2*highN j.s) (n := warmup j+M') (by omega) hM'.ge fun i _ y => no i (by omega)).window.long_or_bare
    wide (S := 2819*highN j.s) (by omega) (by omega)
  rcases h with wh|br
  swap
  · refine ⟨E+highN j.s+q,by omega,fun i x y k c => ?_⟩
    obtain ⟨i,rfl⟩ : ∃ r, i = E+highN j.s+r := ⟨i-(E+highN j.s),by omega⟩
    have := br i (by omega) (by omega) k
    rw [show a+(E+2*highN j.s) = a+highN j.s+(E+highN j.s) by ring,SteadyBirth.date_shift] at this
    exact (this c).elim
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  have wh' : ∀ i, E+highN j.s+q ≤ i → i ≤ E+highN j.s+q+2819*highN j.s → whole j z (a+highN j.s) i := fun i x y => by
    obtain ⟨r,rfl⟩ : ∃ r, i = E+highN j.s+r := ⟨i-(E+highN j.s),by omega⟩
    have := wh r (by omega) (by omega)
    rw [show a+(E+2*highN j.s) = a+highN j.s+(E+highN j.s) by ring] at this
    exact whole_shift.mp this
  rcases W.root_calm T R' A' K wide (b₀ := b₀) (w₀ := E+highN j.s+q) (by omega) wh' (fun m n _ y => arm' m n y) (by omega) with ⟨e,_,y,h⟩|⟨b,b1,b2,wb,x₀,off⟩
  · exact ⟨e,by omega,h⟩
  have sites := fun x => ext_site (R' _ (exit_span (by omega) x).1 (exit_span (by omega) x).2.1)
  rcases W.mended_any T sites wide (w₀ := E+highN j.s+q) (by omega) (by omega) wb off (by omega) with ⟨c,P,c1,c2,px,Me⟩|br
  swap
  · exact ⟨b+1+(cutN j+2*healN j),by omega,fun n x y k c => (br n x (by omega) k c).elim⟩
  rcases W.root_calm T R' A' K wide (b₀ := b₀) (w₀ := c+healN j) (by omega) (fun i x y => Me.rows i x (by omega)) (fun m n _ y => arm' m n y)
    (by omega) with ⟨e,_,y,h⟩|⟨b',x1,x2,rows,y₀,off'⟩
  · exact ⟨e,by omega,h⟩
  have ny : ¬P y₀ := fun h => off' (W.stands_on (w₀ := c+healN j) (by omega) (by omega) rows (by omega) (R := j.s.Q+3) (by omega)
    fun i q1 q2 => Me.spare y₀ h i (by omega) (by omega))
  have e : (!y₀) = x₀ := by
    have : y₀ ≠ x₀ := fun e => ny (e ▸ px)
    revert this; cases x₀ <;> cases y₀ <;> decide
  rcases W.mended_one T sites wide (w₀ := c+healN j) (by omega) x1 rows off' (Me.spare _ (e ▸ px) _ (by omega) (by omega)) (by omega) with M'|br
  swap
  · exact ⟨b'+1+cutN j,by omega,fun n x y k c => (br n x (by omega) k c).elim⟩
  rcases W.root_calm T R' A' K wide (b₀ := b₀) (w₀ := b'+1+healN j) (by omega) (fun i x y => M'.rows i x (by omega)) (fun m n _ y => arm' m n y)
    (by omega) with ⟨e,_,y,h⟩|⟨b₁,x,y,_,y₁,off₁⟩
  · exact ⟨e,by omega,h⟩
  · exact (off₁ (whole.claims (M'.rows (b₁+1) (by omega) (by omega)) (exit_span (by omega) y₁).1 (exit_span (by omega) y₁).2.1)).elim

end
end Gacs.Paper.SteadyBirth
