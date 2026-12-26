module

public import Cont.Scarage
public import Cont.Budget

/-! **After a hit on a row of young or old claims all claims are young or old again.** As `scar_young`, for a band of ages from U-B up to
the turn and up to r after it. So a row which is in the last part of its period when it is hit still ends in time. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k c : ℤ} {a N n m e w r B : ℕ}

/-- **In a band of ages or near the hit.** The band is given by its middle age y and contains the age 0. -/
theorem site_ages_to {y : ℕ} (zero : nearly j.s.U r 0 y) (st : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → k < c ∨ c+w ≤ k → Site j (pt j z k) a N)
    (start : ∀ i ≤ highN j.s, ∀ k, claim j z k (date a i) → nearly j.s.U r (rowAge j z a k i) y) :
    ∀ n ≤ N, ∀ k, claim j z k (date a n) → nearly j.s.U (r+n/lagN j.s) (rowAge j z a k n) y ∨
      (c-((n/lagN j.s:ℕ):ℤ) ≤ k ∧ k < c+w+((n/lagN j.s:ℕ):ℤ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro nN k on
    have rg := claim_range on
    by_cases near : k < c ∨ c+w ≤ k
    swap
    · right
      generalize n/lagN j.s = r
      omega
    rcases Nat.lt_or_ge (highN j.s) n with late|soon
    swap
    · exact .inl ((start n soon k on).mono (Nat.le_add_right _ _))
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    have pos := lag_pos j.s
    have grow {x : ℕ} (h : x ≤ m+1) : x/lagN j.s ≤ (m+1)/lagN j.s := Nat.div_le_div_right h
    have S := st k rg.1 rg.2 near
    have step {u : ℕ} (lag : u+lagN j.s ≤ m+1) : u/lagN j.s+1 ≤ (m+1)/lagN j.s := by
      rw [← Nat.add_div_right u pos]
      exact grow lag
    by_cases old : claim j z k (date a m)
    · by_cases ch : j.A.h (pt j z k) (date a (m+1)) = j.A.h (pt j z k) (date a m)
      · have e : rowAge j z a k (m+1) = rowAge j z a k m := by unfold rowAge; rw [ch]
        rw [e]
        have g := grow (x := m) (by omega)
        refine (ih m (by omega) (by omega) k old).imp (fun h => h.mono (by omega)) fun h => ?_
        generalize m/lagN j.s = r₁ at *
        generalize (m+1)/lagN j.s = r₂ at *
        omega
      have nl : (j.A.F (j.A.h (pt j z k) (date a (m+1)))).kind.live := by
        rw [show (j.A.F (j.A.h (pt j z k) (date a (m+1)))).kind = .member from on.1]; trivial
      obtain ⟨u,r',same,lag⟩ := S.follows_lag nN ch nl
      obtain ⟨made,fl,fh,_,_⟩ := PhysicalRead.floor (c := a+(m+1)) r' lag
      obtain ⟨q,hq⟩ : ∃ q, ⌊u⌋₊ = a+q := ⟨⌊u⌋₊-a,by omega⟩
      have col : j.A.h (pt j z k) (date a q) = j.A.h (pt j z k) (date a m) := by
        rw [← same,floor_state (pt j z k) u,hq]; rfl
      rw [hq] at made
      have cu : claim j z k (date a q) := by
        unfold claim member Stage.markAt at old ⊢
        rwa [col]
      have one := age_made made cu on
      have g := step (u := q) (by omega)
      refine (ih q (by omega) (by omega) k cu).imp (fun h => (one.trans h).mono (by omega)) fun h => ?_
      generalize q/lagN j.s = r₁ at *
      generalize (m+1)/lagN j.s = r₂ at *
      omega
    rcases S.arrives nN old on (by omega) with e|⟨u,dir,lag,don,e⟩
    · exact .inl (by rw [e]; exact zero.mono (Nat.le_add_right _ _))
    have g := step lag
    rw [e]
    refine (ih u (by omega) (by omega) _ don).imp (fun h => h.mono (by omega)) fun h => ?_
    have side : mate k dir = k+1 ∨ mate k dir = k-1 := by cases dir <;> simp [mate]
    generalize u/lagN j.s = r₁ at *
    generalize (m+1)/lagN j.s = r₂ at *
    omega

/-- **The period is long** against R·Q. -/
theorem period_long (F : funded j.s) (K : 4096 ≤ j.s.plan.K) : 2049*(j.s.plan.R*j.s.Q) ≤ j.s.U := by
  have h : 2*(shrinkAges+expandAges) ≤ j.s.plan.R*j.s.next.P := F
  have c2 : 2*(shrinkAges+expandAges) = 26400000000 := by decide
  rw [c2] at h
  have PN : 1 ≤ j.s.next.P := by
    by_contra z
    rw [show j.s.next.P = 0 by omega] at h
    omega
  obtain ⟨X,eX⟩ : ∃ X, X = j.s.plan.R*j.s.next.P*j.s.Q := ⟨_,rfl⟩
  have X2 : j.s.plan.R*j.s.Q ≤ X := by
    rw [eX]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ PN)
  have eU : j.s.U = (2*j.s.plan.K+1)*X+13*j.s.Q := by
    rw [eX]
    unfold Level.U Level.stop Level.growing Level.process Level.compute
    ring
  have big := Nat.mul_le_mul_right X (show 2049 ≤ 2*j.s.plan.K+1 by omega)
  omega

/-- A band of ages around the turn, by its middle. -/
theorem turn_mid {U x r B : ℕ} (rB : B+r+4 ≤ U) (h : x ≤ r ∨ U ≤ x+B) (xU : x < U) : nearly U ((B+r)/2+1) x (U-B+((B+r)/2+1)) := by
  rcases h with h|h
  · exact ⟨(x:ℤ)+B-((B+r)/2+1:ℕ),-1,by rw [abs_le]; constructor <;> push_cast <;> omega,by push_cast; omega⟩
  · exact ⟨(x:ℤ)-(U-B+((B+r)/2+1):ℕ),0,by rw [abs_le]; constructor <;> push_cast <;> omega,by push_cast; ring⟩

theorem turn_out {U x r B s : ℕ} (rB : B+r+2*s+8 ≤ U) (h : nearly U ((B+r)/2+1+s) x (U-B+((B+r)/2+1))) (xU : x < U) :
    x ≤ r+s+2 ∨ U ≤ x+(B+s) := by
  obtain ⟨t,q,t1,e⟩ := h
  rw [abs_le] at t1
  have U0 : (0:ℤ) ≤ U := Int.natCast_nonneg _
  rcases lt_trichotomy q 0 with n|rfl|n
  · rcases lt_or_ge q (-1) with n'|n'
    · have : q*(U:ℤ) ≤ -2*U := mul_le_mul_of_nonneg_right (by omega) U0
      push_cast at *
      omega
    · obtain rfl : q = -1 := by omega
      left; push_cast at *; omega
  · right; push_cast at *; omega
  · have : 1*(U:ℤ) ≤ q*U := mul_le_mul_of_nonneg_right (by omega) U0
    push_cast at *
    omega

/-- **Young or old again after a hit.** -/
theorem scar_turn (K : 4096 ≤ j.s.plan.K) (R : 10000000000000000 ≤ j.s.plan.R) (wide : 160000000000000000 ≤ j.s.Q)
    (st : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → k < c ∨ c+(44:ℕ) ≤ k → Site j (pt j z k) a (e+57*highN j.s))
    (start : ∀ i ≤ highN j.s, ∀ k, claim j z k (date a i) → rowAge j z a k i ≤ r ∨ j.s.U ≤ rowAge j z a k i+B)
    (young : r ≤ 19000000000000*j.s.Q) (old : 4*B ≤ j.s.U) (e2 : e ≤ 60*highN j.s)
    (C : Clean j z (a+e) (2*highN j.s+(warmup j+scarN j))) :
    ∀ m, e+2*highN j.s+warmup j+4*highN j.s+1000000000*(j.s.Q*highN j.s) ≤ m → m ≤ e+2*highN j.s+warmup j+scarN j →
      ∀ k, claim j z k (date a m) → rowAge j z a k m ≤ r+13100000000000*j.s.Q ∨ j.s.U ≤ rowAge j z a k m+(B+13100000000000*j.s.Q) := by
  have H0 := highN_pos j
  have wu : warmup j = 50*highN j.s := rfl
  have cnt : (warmup j+scarN j)/lagN j.s ≤ 5*(1000000000*j.s.Q+56) := by
    refine lag_count j ?_
    unfold scarN
    rw [wu,Nat.add_mul,Nat.mul_assoc]
    omega
  have sp : (e+57*highN j.s)/lagN j.s ≤ 585 := (lag_count j (q := 117) (by omega)).trans (by norm_num)
  have size : 100000000000000*j.s.Q ≤ j.s.U := by
    have h := period_long C.fund K
    have h' := Nat.mul_le_mul_right j.s.Q R
    omega
  have top (k : ℤ) (n : ℕ) : rowAge j z a k n < j.s.U := (j.A.F (j.A.h (pt j z k) (date a n))).age.isLt
  have near := site_ages_to (N := e+57*highN j.s) (turn_mid (x := 0) (U := j.s.U) (r := r) (B := B) (by omega) (.inl (Nat.zero_le _)) (by omega)) st
    fun i iH k on => turn_mid (by omega) (start i iH k on) (top k i)
  obtain ⟨M,hM⟩ : ∃ M, M = 5*(1000000000*j.s.Q+56)+11 := ⟨_,rfl⟩
  obtain ⟨o,ho⟩ : ∃ o, o = r+590+M+1 := ⟨_,rfl⟩
  obtain ⟨o',ho'⟩ : ∃ o', o' = B+590+M+1 := ⟨_,rfl⟩
  obtain ⟨c',hc⟩ : ∃ c' : ℤ, c' = max 0 (min (c-600) (j.s.Q-1300)) := ⟨_,rfl⟩
  have c1 : 0 ≤ c' := by omega
  have c2 : c'+(1300:ℕ) ≤ j.s.Q := by omega
  have far (n : ℕ) (nN : n ≤ e+57*highN j.s) (k : ℤ) (on : claim j z k (date a n)) :
      (rowAge j z a k n ≤ r+590 ∨ j.s.U ≤ rowAge j z a k n+(B+590)) ∨ (c' ≤ k ∧ k < c'+(1300:ℕ)) := by
    have rg := claim_range on
    have g : n/lagN j.s ≤ 585 := (Nat.div_le_div_right nN).trans sp
    have lt : rowAge j z a k n < j.s.U := (j.A.F (j.A.h (pt j z k) (date a n))).age.isLt
    generalize hx : n/lagN j.s = x at g
    refine (near n nN k on).imp (fun h => ?_) fun h => ?_
    · rw [hx] at h
      have := turn_out (by omega) h lt
      omega
    · rw [hx] at h; omega
  let f (k : ℤ) : ℕ := rowAge j z (a+e) k (2*highN j.s)
  have fU (k : ℤ) : f k < j.s.U := (j.A.F (j.A.h (pt j z k) (date (a+e) (2*highN j.s)))).age.isLt
  have fe (k : ℤ) : f k = rowAge j z a k (e+2*highN j.s) := by
    change rowAge j z (a+e) k (2*highN j.s) = _
    unfold rowAge; rw [date_shift]
  obtain ⟨i,iw,free⟩ := free_threshold f c' 1300 M o
  obtain ⟨i',iw',free'⟩ := free_threshold (fun k => j.s.U-1-f k) c' 1300 M o'
  have ib := Nat.mul_le_mul_right (2*M+2) iw
  have ib' := Nat.mul_le_mul_right (2*M+2) iw'
  obtain ⟨A,hA⟩ : ∃ A, A = o+i*(2*M+2) := ⟨_,rfl⟩
  obtain ⟨A',hA'⟩ : ∃ A', A' = o'+i'*(2*M+2) := ⟨_,rfl⟩
  rw [← hA] at free
  rw [← hA'] at free'
  have A1 : o ≤ A := by rw [hA]; exact Nat.le_add_right _ _
  have A2 : A ≤ r+13090000000000*j.s.Q := by omega
  have A1' : o' ≤ A' := by rw [hA']; exact Nat.le_add_right _ _
  have A2' : A' ≤ B+13090000000000*j.s.Q := by omega
  clear hA hA' ib ib'
  have at0 (k : ℤ) (on : claim j z k (date (a+e) (2*highN j.s))) :
      (f k+M < A ∨ A+M < f k) ∧ (f k+M < j.s.U-1-A' ∨ j.s.U-1-A'+M < f k) := by
    rw [date_shift] at on
    have := fU k
    rcases far _ (by omega) k on with h|h
    · rw [← fe] at h; omega
    · have a := free k h.1 h.2
      have b := free' k h.1 h.2
      change j.s.U-1-f k+M < A' ∨ A'+M < j.s.U-1-f k at b
      omega
  have T := C.band (s := 2*highN j.s) (M := M) (A := A) (B := j.s.U-1-A') le_rfl (by omega) (by omega) (by omega) (by omega)
    (fun k on => (at0 k on).1) fun k on => (at0 k on).2
  have ra (k : ℤ) (n : ℕ) : rowAge j z (a+e+2*highN j.s) k n = rowAge j z a k (e+2*highN j.s+n) := by
    unfold rowAge; rw [date_shift,date_shift]; rw [Nat.add_assoc]
  have end' := T.few (w := 1300) (e := c') wide (by unfold scarN; omega) (by norm_num) (by norm_num) c1 c2 fun n k n1 n2 on hk => by
    have on' : claim j z k (date a (e+2*highN j.s+n)) := by
      rw [date_shift,date_shift,← Nat.add_assoc] at on; exact on
    have hk : A ≤ rowAge j z (a+e+2*highN j.s) k n ∧ rowAge j z (a+e+2*highN j.s) k n < j.s.U-1-A' := hk
    rw [ra] at hk
    rcases far _ (by omega) k on' with h|h
    · omega
    · exact h
  intro m m1 m2 k on
  obtain ⟨n,rfl⟩ : ∃ n, m = e+2*highN j.s+n := ⟨m-(e+2*highN j.s),by omega⟩
  have no := end' n (by omega) (by omega) k (by rw [date_shift,date_shift,← Nat.add_assoc]; exact on)
  have no : ¬(A ≤ rowAge j z (a+e+2*highN j.s) k n ∧ rowAge j z (a+e+2*highN j.s) k n < j.s.U-1-A') := no
  rw [ra] at no
  have lt : rowAge j z a k (e+2*highN j.s+n) < j.s.U := (j.A.F (j.A.h (pt j z k) (date a (e+2*highN j.s+n)))).age.isLt
  omega

end
end Gacs.Paper.SteadyBirth
