module

public import Cont.Shortopen
public import Cont.Limbhot
public import Cont.Limbside

/-! **The sender's own row leaves its old period.** From a whole row near the turn of its period on, on clean ground: no later than
5·10¹² Q upper dwells after it, all claims of the row are away from their last ages for the time the arm needs to come to its end. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z o k : ℤ} {a N N₁ n s i w₀ : ℕ} {lo : Time}

/-- **No conversion as long as the row is seen**, over several strips: after r steps the base was bare for a long time, or there is still a
claim and no conversion took place. -/
theorem Clean.free_or_bare (C : Clean j z a N) (wide : 160000000000000000 ≤ j.s.Q) (here : ∃ k, claim j z k (date a s)) {V : ℕ} (hV : V = 100000000000*(j.s.Q*highN j.s)) (r : ℕ) :
    s+(r*12+13)*V ≤ N →
    (∃ e, s+11*V ≤ e ∧ e ≤ s+r*12*V ∧
      ∀ i, e ≤ i → i ≤ e+V → bare j z (date a i)) ∨
    ∃ s', s+r*11*V ≤ s' ∧ s' ≤ s+r*12*V ∧ (∃ k, claim j z k (date a s')) ∧
      ∀ n, s+burst j ≤ n → n ≤ s'+reachN j → ¬hot j z a n := by
  have H := highN_pos j
  have one : 1000*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ (by omega)
  have eb : burst j = 533*(j.s.Q*highN j.s)+267*highN j.s := rfl
  have er : reachN j = 1300000000000*(j.s.Q*highN j.s) := rfl
  have wu : warmup j = 50*highN j.s := rfl
  have sk : Window.seekN j = 98000000000*(j.s.Q*highN j.s) := rfl
  have gap {s' : ℕ} (c : ∃ k, claim j z k (date a s')) (n : ℕ) (x : s'+burst j ≤ n) (y : n ≤ s'+reachN j) (nN : n ≤ N) : ¬hot j z a n := by
    intro h
    obtain ⟨k,c⟩ := c
    have R := (C.part (m := s') (n := n-s') (by omega)).rowsites
    refine R.before (n := n-s') (m := 0) (by omega) le_rfl (hot_shift.mpr (by rwa [show s'+(n-s') = n by omega])) (by omega) k ?_
    rw [SteadyBirth.date_shift]
    exact c
  generalize hX : j.s.Q*highN j.s = X at *
  induction r with
  | zero =>
    intro room
    exact .inr ⟨s,by omega,by omega,here,fun n x y => gap here n x y (by omega)⟩
  | succ r ih =>
    intro room
    have e1 : (r+1)*12*V = r*12*V+12*V := by ring
    have e2 : (r+1)*11*V = r*11*V+11*V := by ring
    have e3 : ((r+1)*12+13)*V = r*12*V+25*V := by ring
    have e4 : (r*12+13)*V = r*12*V+13*V := by ring
    rcases ih (by omega) with ⟨e,x,y,h⟩|⟨s',x,y,c,free⟩
    · exact .inl ⟨e,x,by omega,h⟩
    obtain ⟨m₀,hm⟩ : ∃ m₀, m₀ = s'+11*V := ⟨_,rfl⟩
    obtain ⟨L,hL⟩ : ∃ L, L = 2*V := ⟨_,rfl⟩
    have P : Clean j z (a+m₀) L := C.part (m := m₀) (n := L) (by omega)
    obtain ⟨q,q1,q2,h⟩ := P.after wide (S := 0) (m := highN j.s) (Nat.zero_le _) le_rfl (by omega) fun i iN _ on =>
      free _ (by omega) (by omega) (hot_shift.mp on)
    rcases h with wh|br
    · have w := wh q le_rfl (by omega)
      have c' : claim j z 0 (date a (m₀+q)) := by
        have := w.claims (k := 0) le_rfl (by omega)
        rwa [SteadyBirth.date_shift] at this
      refine .inr ⟨m₀+q,by omega,by omega,⟨0,c'⟩,fun n x' y' => ?_⟩
      rcases le_or_gt n (s'+reachN j) with h|h
      · exact free n x' h
      · exact gap ⟨0,c'⟩ n (by omega) y' (by omega)
    · refine .inl ⟨m₀+q,by omega,by omega,fun i x' y' => ?_⟩
      have := br (i-m₀) (by omega) (by omega)
      rwa [SteadyBirth.date_shift,show m₀+(i-m₀) = i by omega] at this

/-- **A young row stays whole and low** for a time which is short against the period. -/
theorem Window.young_long (W : Window j z a N) (T : Thaws j z a N) (R : Rowsites j z a N) (size : 1000 ≤ j.s.Q) (late : 43*highN j.s ≤ w₀)
    (wi : w₀+2819*highN j.s ≤ i) (row : ∀ i', w₀ ≤ i' → i' ≤ i → whole j z a i') (y : young j z a i) {L : ℕ} (LQ : 2*j.s.Q+L+4 < j.s.U) :
    ∀ n, i ≤ n → n ≤ i+L*lowN j.s → n ≤ N → (∀ i', w₀ ≤ i' → i' ≤ n → whole j z a i') ∧
      ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k n ≤ j.s.Q+L := by
  have two := two_le j
  have H := highN_pos j
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  have ages : ∀ n, i ≤ n → n ≤ i+L*lowN j.s → n ≤ N → (∀ i', w₀ ≤ i' → i' ≤ n → whole j z a i') →
      ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k n ≤ j.s.Q+L := fun n i1 i2 nN w k k0 kQ => by
    have := W.slow_by (ext_site (R k k0 kQ)) (by omega) k0 kQ i1 nN (fun i' x _ => whole.claims (w i' (by omega) (by omega)) k0 kQ)
      (fun i' x _ => T w₀ i' (by omega) (by omega) (fun q x' _ => w q x' (by omega)) k k0 kQ) i2
    have := y.1 k k0 kQ
    omega
  have rows : ∀ n, i ≤ n → n ≤ i+L*lowN j.s → n ≤ N → ∀ i', w₀ ≤ i' → i' ≤ n → whole j z a i' := by
    intro n i1
    induction n, i1 using Nat.le_induction with
    | base => exact fun _ _ => row
    | succ n i1 ih =>
      intro i2 nN
      have w := ih (by omega) (by omega)
      have wn : whole j z a (n+1) := by
        by_contra bad
        obtain ⟨x,off⟩ := W.breaks (w₀ := w₀) late (by omega) nN w (by omega) bad
        obtain ⟨e0,eQ,_,_⟩ := exit_span (j := j) (by omega) x
        obtain ⟨u,C,r,_⟩ := W.broken (w₀ := w₀) (by omega) nN (by omega) e0 eQ w off
        have Sp := C.spread
        have un := C.lt
        have top : rowAge j z a (exitSite j x) u = j.s.U-1 := r.2.1.1
        have e1 : rowAge j z a (exitSite j x) n = rowAge j z a (exitSite j x) u := by
          unfold rowAge; rw [Sp.2.2.1 n (by omega) (by omega)]
        have := ages n i1 (by omega) (by omega) w (exitSite j x) e0 eQ
        have := y.1 (exitSite j x) e0 eQ
        omega
      intro q x x'
      rcases Nat.lt_or_ge n q with h|h
      · rw [show q = n+1 by omega]; exact wn
      · exact w q x h
  exact fun n i1 i2 nN => ⟨rows n i1 i2 nN,ages n i1 i2 nN (rows n i1 i2 nN)⟩

theorem round_size (F : funded j.s) (wide : 160000000000000000 ≤ j.s.Q) :
    roundM j (14000000000*j.s.Q) ≤ 5500000000000*(j.s.Q*highN j.s) := by
  have one : 160000000000000000*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ wide
  have g := grow_place F
  have big := big_age F
  have e1 : roundM j (14000000000*j.s.Q) = 2819*highN j.s+passM j (14000000000*j.s.Q+j.s.Q)+(cutN j+mendN j) := rfl
  have e2 : passM j (14000000000*j.s.Q+j.s.Q) = 1848000001005*(j.s.Q*highN j.s)+138*highN j.s := by unfold passM topM; ring
  have e3 : cutN j = 1000000000*(j.s.Q*highN j.s) := rfl
  have e4 : mendN j = 5*(8151000000000*highN j.s)+2*passN j := rfl
  have e5 : passN j = topN j+(j.s.Q+1)*(136*highN j.s) := rfl
  have e6 : (j.s.Q+1)*(136*highN j.s) = 136*(j.s.Q*highN j.s)+136*highN j.s := by ring
  have e7 : topN j ≤ (1742400000869*j.s.Q+2)*highN j.s := by
    unfold topN
    exact Nat.mul_le_mul_right _ (by omega)
  have e8 : (1742400000869*j.s.Q+2)*highN j.s = 1742400000869*(j.s.Q*highN j.s)+2*highN j.s := by ring
  omega

/-- **The old period of the row is over.** The row is whole for 4000 Q upper dwells up to the date N₁, where one pitch is near the end of
the period. -/
theorem Clean.old_gone (C : Clean j z a N) (A : armSites j z a N) (dry : j.rimClear z lo (date a N)) (l : lo+j.s.high < date a 0)
    (wide : 160000000000000000 ≤ j.s.Q) (row : ∀ i, N₁ ≤ i+4000*(j.s.Q*highN j.s) → i ≤ N₁ → whole j z a i)
    (sN : 4000*(j.s.Q*highN j.s) ≤ N₁) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (high : j.s.U ≤ rowAge j z a k N₁+14000000000*j.s.Q)
    (K : 4096 ≤ j.s.plan.K) (room : N₁+7000000000000*(j.s.Q*highN j.s) ≤ N) :
    ∃ e, N₁ ≤ e ∧ e ≤ N₁+5600000000000*(j.s.Q*highN j.s) ∧ ∀ n, e ≤ n → n ≤ e+limbN j → ∀ k, claim j z k (date a n) →
      rowAge j z a k n+4*j.s.Q < j.s.U := by
  have H := highN_pos j
  have two := two_le j
  have ratio := low_high j.s
  have big := big_age C.fund
  have cf := compute_far C.fund K
  have one : 160000000000000000*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ wide
  have eb : burst j = 533*(j.s.Q*highN j.s)+267*highN j.s := rfl
  have er : reachN j = 1300000000000*(j.s.Q*highN j.s) := rfl
  have wu : warmup j = 50*highN j.s := rfl
  have hE : j.s.Q*(266*highN j.s) = 266*(j.s.Q*highN j.s) := by ring
  have rat : 402*highN j.s ≤ 403*lowN j.s := SteadyBirth.ratio j.s
  have eL : limbN j ≤ 1600*(j.s.Q*highN j.s) := by
    have : limbN j = due j.s.Q (4*j.s.Q) j.s.Q*highN j.s+264*(j.s.Q*highN j.s)+267*highN j.s := rfl
    have h : due j.s.Q (4*j.s.Q) j.s.Q ≤ 1264*j.s.Q+2 := by unfold due; omega
    have := Nat.mul_le_mul_right (highN j.s) h
    have : (1264*j.s.Q+2)*highN j.s = 1264*(j.s.Q*highN j.s)+2*highN j.s := by ring
    omega
  have eM : roundM j (14000000000*j.s.Q) ≤ 5500000000000*(j.s.Q*highN j.s) := round_size C.fund wide
  obtain ⟨X,hX⟩ : ∃ X, j.s.Q*highN j.s = X := ⟨_,rfl⟩
  rw [hX] at one eb er hE eL eM row sN room ⊢
  obtain ⟨s,hs⟩ : ∃ s, N₁ = s+4000*X := ⟨N₁-4000*X,by omega⟩
  rcases C.free_or_bare wide (s := s) ⟨0,(row s (by omega) (by omega)).claims le_rfl (by omega)⟩ rfl 4 (by rw [hX]; omega) with ⟨e,x,y,br⟩|⟨s',x,y,_,free⟩
  · rw [hX] at x y br
    exact ⟨e,by omega,by omega,fun n x' y' k c => (br n x' (by omega) k c).elim⟩
  rw [hX] at x y
  -- a window of 5.6·10¹² Q upper dwells
  obtain ⟨M,hM⟩ : ∃ M, s+600*X+(warmup j+M) = N₁+5600000000000*X := ⟨N₁+5600000000000*X-(s+600*X)-warmup j,by omega⟩
  have mN : s+600*X+(warmup j+M) ≤ N := by omega
  have W : Window j z (a+(s+600*X)) (warmup j+M) :=
    (C.dry (m := s+600*X) (n := warmup j+M) (by omega) mN fun i _ y => free i (by omega) (by omega)).window
  have R : Rowsites j z (a+(s+600*X)) (warmup j+M) := (C.part mN).rowsites
  have A' : armSites j z (a+(s+600*X)) (warmup j+M) := fun b k kQ => site_trunc (A.shift (r := s+600*X) (by omega) b k kQ) (by omega)
  have T : Thaws j z (a+(s+600*X)) (warmup j+M) := thaws_of (lo := lo) (fun x r v h q => dry x r v h (q.trans (by
    rw [SteadyBirth.date_shift]; exact date_le.mpr mN))) (l.trans_le (by rw [SteadyBirth.date_shift]; exact date_le.mpr (by omega)))
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  have ra (k : ℤ) (n : ℕ) : rowAge j z (a+(s+600*X)) k n = rowAge j z a k (s+600*X+n) := by unfold rowAge; rw [SteadyBirth.date_shift]
  rcases W.round_far T A' (fun x => ext_site (R _ (exit_span (by omega) x).1 (exit_span (by omega) x).2.1)) wide (w₀ := 3400*X-2819*highN j.s) (M := 14000000000*j.s.Q)
    (by omega) le_rfl (by omega) (by omega) k0 kQ (by rw [ra,show s+600*X+(3400*X-2819*highN j.s+2819*highN j.s) = N₁ by omega]; exact high)
    (fun i x y => whole_shift.mpr (row _ (by omega) (by omega))) (by omega) with ⟨i,i1,i2,yg,wh⟩|br
  · refine ⟨s+600*X+i,by omega,by omega,fun n x y k c => ?_⟩
    have cr := claim_range c
    have h := (W.young_long T R (w₀ := i-2819*highN j.s) (by omega) (by omega) (by omega) (fun i' x y => wh i' (by omega) y) yg (L := 1700*j.s.Q) (by omega)
      (n-(s+600*X)) (by omega) ?_ (by omega)).2 k cr.1 cr.2
    · rw [ra,show s+600*X+(n-(s+600*X)) = n by omega] at h
      omega
    · have : 1700*j.s.Q*lowN j.s = 1700*(j.s.Q*lowN j.s) := by ring
      have r2 := Nat.mul_le_mul_left j.s.Q rat
      have e1 : j.s.Q*(402*highN j.s) = 402*(j.s.Q*highN j.s) := by ring
      have e2 : j.s.Q*(403*lowN j.s) = 403*(j.s.Q*lowN j.s) := by ring
      omega
  · refine ⟨s+600*X+(3400*X-2819*highN j.s+roundM j (14000000000*j.s.Q)),by unfold roundM; omega,by omega,fun n x y k c => ?_⟩
    have := br (n-(s+600*X)) (by omega) (by omega) k
    rw [SteadyBirth.date_shift,show s+600*X+(n-(s+600*X)) = n by omega] at this
    exact (this c).elim

end
end Gacs.Paper.SteadyBirth
