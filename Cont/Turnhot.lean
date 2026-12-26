module

public import Cont.Hotwave

/-! **A growth cell at the last age leads to a fresh row.** On a clean strip, late enough, one growth cell of the line of the target
at the last age shows a full arm for the 467 Q H dates before. Its last ages pass in order (`hot_wave`) and no cell of it stands at
the last age 267 H before its end, so it is primed there, and the row of z is fresh soon after. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {o z k : ℤ} {a N n h : ℕ} {D : Bool} {lo : Time}

/-- **A growth cell at the last age leads to a fresh row.** -/
theorem Clean.hot_fresh {D : Bool} {u : ℕ} (P : Clean j o a N) (A : armSites j o a N) (dry : j.rimClear o lo (date a N)) (l : lo+j.s.high < date a 0)
    (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q) (ez : z = pt j o (sign D*j.s.Q)) (Ta : Tame j z (a+u) (N-u) D) (uh : u+1000*(j.s.Q*highN j.s) ≤ h) (C : Clean j z a N)
    (size : N ≤ 5000000000000000*(j.s.Q*lowN j.s)) (O : Order j z a N D)
    (late : bareN j+1000*(j.s.Q*highN j.s) ≤ h) (hN : h+600*(j.s.Q*highN j.s) ≤ N)
    (al : alone j z (a+(h-1000*(j.s.Q*highN j.s))) (1600*(j.s.Q*highN j.s))) (k0 : 0 ≤ k) (kQ : k < j.s.Q)
    (on : arm j (pt j z k) (date a h)) (ng : ¬seedAt j (pt j z k) (date a h)) (ad : rawAt j (pt j z k) (date a h) = k+sign D*j.s.Q)
    (last : ageOf j (pt j z k) (date a h) = j.s.U-1) :
    ∃ q, h < q+533*(j.s.Q*highN j.s) ∧ q ≤ h+534*(j.s.Q*highN j.s) ∧
      (∀ l : ℤ, 0 ≤ l → l < j.s.Q → ∀ m, h ≤ m+1000*(j.s.Q*highN j.s) → m+533*(j.s.Q*highN j.s) ≤ h → armAt j z D l (date a m)) ∧
      (∃ l : ℤ, 0 ≤ l ∧ l < j.s.Q ∧ ∀ m, h ≤ m+1000*(j.s.Q*highN j.s) → m < q → armAt j z D l (date a m)) ∧
      (∀ m, q ≤ m → m ≤ q+2000000000000*highN j.s → fresh j z a m) ∧
      ∀ l : ℤ, 0 ≤ l → l < j.s.Q → ∀ m, h ≤ m+1000*(j.s.Q*highN j.s) → m ≤ q+2000000000000*highN j.s → mixedAt j z D l (date a m) := by
  have H1 : 1 ≤ highN j.s := (low_pos j.s).trans_le (low_high j.s)
  have F := P.hot_full A dry l K wide ez C late (by omega) k0 kQ on ng ad last
  have big := Nat.mul_le_mul_right (highN j.s) wide
  obtain ⟨X,hX⟩ : ∃ X, X = j.s.Q*highN j.s := ⟨_,rfl⟩
  rw [← hX] at late hN al F big uh ⊢
  obtain ⟨r,hr⟩ : ∃ r, r = h-1000*X := ⟨_,rfl⟩
  rw [← hr] at al F
  have C1 : Clean j z (a+r) (1600*X) := C.part (by omega)
  have bits : ∀ i, i < j.s.Q → ∀ m, m ≤ 467*X → (cellAt j z (a+r) D i m).doomed = false := fun i iQ m mM => by
    obtain ⟨l0,lQ⟩ := spot_in (j := j) (D := D) iQ
    have x := F i iQ m mM
    unfold cellAt
    rw [date_shift] at x ⊢
    exact P.stem_plain A dry l K wide ez (by omega) (by omega) l0 lQ x
  have top : ∀ i, i < j.s.Q → ∀ m, m ≤ 467*X-267*highN j.s → tAge j z (a+r) D i m+1 < j.s.U := fun i iQ m mM => by
    obtain ⟨l0,lQ⟩ := spot_in (j := j) (D := D) iQ
    have no : tAge j z (a+r) D i m ≠ j.s.U-1 := burnt (C1.rowsites _ l0 lQ) (m := m) (n := m+267*highN j.s) le_rfl (by omega)
      fun q _ qn => (F i iQ q (by omega)).arm
    have : tAge j z (a+r) D i m < j.s.U := (cellAt j z (a+r) D i m).age.isLt
    omega
  have wv := P.hot_wave A dry l K wide ez C (late := by rw [← hX]; exact late) (by omega) k0 kQ on ng ad last
  rw [← hX,← hr] at wv
  have R := C1.prime (Ta.later (by omega) (by omega)) al (O.part (by omega)) (M := 467*X-267*highN j.s) (fun i iQ m mM => F i iQ m (by omega)) (by omega) (by omega) top wv (fun i iQ => by
      obtain ⟨l0,lQ⟩ := spot_in (j := j) (D := D) iQ
      have e : r+1000*X = h := by omega
      exact (C.part (m := r) (n := 1000*X) (by omega)).rowsites.old_start k0 kQ (by rw [date_shift,e]; exact aim_of on ad k0 kQ) (by
        rw [date_shift,e]; exact last) hX l0 lQ) (fun i iQ m mM => bits i iQ m (by omega)) fun i m x => by
    obtain ⟨l0,lQ⟩ := spot_in (j := j) (D := D) x.1
    have h1 := x.2.2
    have h2 := x.2.1
    rw [date_shift] at h1 ⊢
    exact P.stem_unspent A dry l K wide ez C size (by omega) (by omega) l0 lQ h1
  obtain ⟨M,hM⟩ : ∃ M, M = 467*X-267*highN j.s-22*highN j.s := ⟨_,rfl⟩
  rw [← hM] at R
  have sh (m : ℕ) : date (a+r+M) m = date a (r+M+m) := by rw [date_shift,date_shift,Nat.add_assoc]
  obtain ⟨i,iQ,ei⟩ := spot_onto (j := j) k0 kQ D
  obtain ⟨c,c1,cl⟩ := R.first wide iQ (n := h-(r+M)) (by
    unfold tAge cellAt
    rw [sh,ei,show r+M+(h-(r+M)) = h by omega]
    exact last) (by omega) (by omega)
  obtain ⟨l1,l2⟩ := spot_in (j := j) (D := D) iQ
  obtain ⟨q,q1,q2,⟨i₀,iQ₀,arms⟩,fr,mix⟩ := R.done wide l1 l2 cl (by omega)
  have early : ∀ l : ℤ, 0 ≤ l → l < j.s.Q → ∀ m, h ≤ m+1000*X → m+533*X ≤ h → armAt j z D l (date a m) := fun l l0 lQ m m1 m2 => by
    obtain ⟨i',iQ',e'⟩ := spot_onto (j := j) l0 lQ D
    have x := F i' iQ' (m-r) (by omega)
    rwa [e',date_shift,show r+(m-r) = m by omega] at x
  have after : h < r+M+q+533*X := by
    by_contra! le
    have f := fresh_shift (fresh_shift (fr q le_rfl (by omega)))
    rw [show r+(M+q) = r+M+q by omega] at f
    have Q2 := two_le j
    exact (early 0 le_rfl (by omega) (r+M+q) (by omega) (by omega)).not_claim (f.row 0 le_rfl (by omega)).1
  refine ⟨r+M+q,after,by omega,early,?_,fun m m1 m2 => ?_,fun l l0 lQ m m1 m2 => ?_⟩
  · obtain ⟨y0,yQ⟩ := spot_in (j := j) (D := D) iQ₀
    refine ⟨_,y0,yQ,fun m m1 m2 => ?_⟩
    rcases le_total (m+533*X) h with e|e
    · exact early _ y0 yQ m m1 e
    · have x := arms (m-(r+M)) (by omega)
      rwa [sh,show r+M+(m-(r+M)) = m by omega] at x
  · have f := fresh_shift (fresh_shift (fr (m-(r+M)) (by omega) (by omega)))
    rwa [show r+(M+(m-(r+M))) = m by omega] at f
  · rcases le_total (m+533*X) h with e|e
    · exact .inl (early l l0 lQ m m1 e)
    · obtain ⟨i',iQ',e'⟩ := spot_onto (j := j) l0 lQ D
      have x := mix i' iQ' (m-(r+M)) (by omega)
      rwa [e',sh,show r+M+(m-(r+M)) = m by omega] at x

end
end Gacs.Paper.SteadyBirth
