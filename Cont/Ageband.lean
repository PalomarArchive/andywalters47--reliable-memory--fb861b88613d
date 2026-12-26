module

public import Cont.Hue

/-! **Every age comes from an age of an earlier date.** Ages move by one step at most in a quarter of a dwell, in both directions and
across the end of the period, and a newborn has the age of its donor. So the claims with an age between two thresholds are a class
(`Hue`), if no claim of the first date is near a threshold. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m u w s A B M : ℕ} {dir : Bool}

/-- The ages x and y are r steps apart at most, modulo U. -/
def nearly (U r x y : ℕ) : Prop := ∃ t q : ℤ, |t| ≤ r ∧ (x:ℤ) = y+t+q*U

theorem nearly.refl (U r x : ℕ) : nearly U r x x := ⟨0,0,by simp,by simp⟩
theorem nearly.mono {U r r' x y : ℕ} (h : nearly U r x y) (l : r ≤ r') : nearly U r' x y := by
  obtain ⟨t,q,a,b⟩ := h; exact ⟨t,q,a.trans (by exact_mod_cast l),b⟩
theorem nearly.trans {U r r' x y v : ℕ} (h : nearly U r x y) (h' : nearly U r' y v) : nearly U (r+r') x v := by
  obtain ⟨t,q,a,b⟩ := h
  obtain ⟨t',q',a',b'⟩ := h'
  refine ⟨t+t',q+q',(abs_add_le t t').trans (by push_cast; omega),?_⟩
  rw [b,b']; ring
theorem nearly.symm {U r x y : ℕ} (h : nearly U r x y) : nearly U r y x := by
  obtain ⟨t,q,a,b⟩ := h
  exact ⟨-t,-q,by rwa [abs_neg],by rw [b]; ring⟩

theorem nearly.cases {U r x y : ℕ} (h : nearly U r x y) (hx : x < U) (hy : y < U) (hr : r ≤ U) :
    ∃ t : ℤ, -r ≤ t ∧ t ≤ r ∧ ((x:ℤ) = y+t ∨ (x:ℤ) = y+t+U ∨ (x:ℤ) = y+t-U) := by
  obtain ⟨t,q,h1,h2⟩ := h
  obtain ⟨t1,t2⟩ := abs_le.mp h1
  refine ⟨t,t1,t2,?_⟩
  have q1 : -2 < q := by
    by_contra h; push Not at h
    have := mul_le_mul_of_nonneg_right h (Int.natCast_nonneg U)
    omega
  have q2 : q < 2 := by
    by_contra h; push Not at h
    have := mul_le_mul_of_nonneg_right h (Int.natCast_nonneg U)
    omega
  obtain rfl|rfl|rfl : q = -1 ∨ q = 0 ∨ q = 1 := by omega
  all_goals omega

/-- **One call of a member** moves the age by one step at most. -/
theorem age_call (C : Call j z a k u w) (c0 : claim j z k (date a u)) (c1 : claim j z k (date a w)) :
    nearly j.s.U 1 (rowAge j z a k w) (rowAge j z a k u) := by
  have f := j.physical (atTime j.A.h (date a u)) (pt j z k) _ C.made
  have m : (j.A.F (j.A.h (pt j z k) (date a u))).kind = .member := c0.1
  have m' : (j.A.F (j.A.h (pt j z k) (date a w))).kind = .member := c1.1
  have top : rowAge j z a k u < j.s.U := (j.A.F (j.A.h (pt j z k) (date a u))).age.isLt
  by_cases cold : (j.A.F (j.A.h (pt j z k) (date a u))).frozen.val = 0
  · have : rowAge j z a k w = rowAge j z a k u ∨ rowAge j z a k w = rowAge j z a k u+1 ∨
        (rowAge j z a k w = 0 ∧ rowAge j z a k u+1 = j.s.U) := by
      rcases Nat.lt_or_ge (rowAge j z a k u) (j.s.U-1) with low|high
      · exact (calm_owed f m m' cold (.inr low)).1.imp id .inl
      · have e : rowAge j z a k u = j.s.U-1 := by omega
        have eU : (p.lev j.n).U = j.s.U := rfl
        rcases last_step f m m' e cold with h|⟨h,_⟩
        · exact .inr (.inr ⟨h,by omega⟩)
        · exact .inl (h.trans e.symm)
    rcases this with h|h|⟨h,h'⟩
    · rw [h]; exact nearly.refl ..
    · exact ⟨1,0,by simp,by rw [h]; push_cast; ring⟩
    · exact ⟨1,-1,by simp,by rw [h]; push_cast; omega⟩
  · have live : (j.readControl (pt j z k) (date a u)).center.2.kind.live := by
      change (j.A.F (j.A.h (pt j z k) (date a u))).kind.live
      rw [m]; trivial
    have next : (j.data (pt j z k) (date a w)).kind.live := by
      change (j.A.F (j.A.h (pt j z k) (date a w))).kind.live
      rw [m']; trivial
    have eq := f.head next.1
    rcases (f.survivor live next).2 with ⟨_,e⟩|⟨fin,nt,_⟩
    swap
    · exact (cold (fin.2.2.2.1.resolve_right fun h => nt (.inl h.2.1))).elim
    rw [e] at eq
    have aa := congrArg Head.age eq
    change _ = ageOut _ at aa
    rw [ageOut,ite_eq_left ⟨m,cold⟩] at aa
    unfold rephase at aa
    have ac := adjust_cases (cells (j.readControl (pt j z k) (date a u))).center.age (j.readControl (pt j z k) (date a u)).center.2.raise
    split_ifs at aa with mv pm
    · have bb := congrArg Fin.val aa
      change rowAge j z a k w = _ at bb
      change if _ then (_ = rowAge j z a k u+1 ∨ (rowAge j z a k u+1 = j.s.U ∧ _)) else (_ = rowAge j z a k u ∨ (rowAge j z a k u = 0 ∧ _)) at ac
      rw [← bb] at ac
      split_ifs at ac
      · rcases ac with h|⟨h,h'⟩
        · exact ⟨1,0,by simp,by rw [h]; push_cast; ring⟩
        · exact ⟨1,-1,by simp,by rw [h']; push_cast; omega⟩
      · rcases ac with h|⟨h,h'⟩
        · exact ⟨-1,0,by simp,by omega⟩
        · have h' : rowAge j z a k w+1 = j.s.U := h'
          exact ⟨-1,1,by simp,by rw [h]; push_cast; omega⟩
    all_goals
      have bb := congrArg Fin.val aa
      change rowAge j z a k w = rowAge j z a k u at bb
      rw [bb]
      exact nearly.refl ..

/-- **The ages of a claim along the dates.** -/
theorem Window.age_drift (W : Window j z a N) (early : highN j.s ≤ m+1) (mn : m ≤ n) (nN : n ≤ N)
    (on : ∀ i, m ≤ i → i ≤ n → claim j z k (date a i)) :
    nearly j.s.U ((n-m)/lagN j.s+1) (rowAge j z a k n) (rowAge j z a k m) := by
  have r := claim_span (on m le_rfl mn)
  have pos := lag_pos j.s
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_or_lt_of_le mn with rfl|lt
    · exact nearly.refl ..
    obtain ⟨n,rfl⟩ : ∃ n', n = n'+1 := ⟨n-1,by omega⟩
    have cn := on n (by omega) (by omega)
    have cn' := on (n+1) (by omega) le_rfl
    by_cases same : j.A.h (pt j z k) (date a (n+1)) = j.A.h (pt j z k) (date a n)
    · have e : rowAge j z a k (n+1) = rowAge j z a k n := by unfold rowAge; rw [same]
      rw [e]
      exact (ih n (by omega) (by omega) (by omega) fun i x y => on i x (by omega)).mono
        (Nat.succ_le_succ (Nat.div_le_div_right (by omega)))
    obtain ⟨u,C⟩ := W.call_of (k := k) (n := n) (by omega) (by omega) (by omega) nN (next_date same) (.inl cn.1)
    have S := C.spread
    have un := C.lt
    have held (i : ℕ) (x : u ≤ i) (y : i ≤ n) : j.A.h (pt j z k) (date a i) = j.A.h (pt j z k) (date a u) := S.2.2.1 i x (by omega)
    have cu : claim j z k (date a u) := by
      have := cn
      unfold claim member Stage.markAt at this ⊢
      rwa [← held n (by omega) le_rfl]
    have st := age_call C cu cn'
    rcases Nat.lt_or_ge u m with q|q
    · have e : rowAge j z a k m = rowAge j z a k u := by unfold rowAge; rw [held m q.le (by omega)]
      rw [e]
      exact st.mono (Nat.le_add_left 1 _)
    · have := st.trans (ih u (by omega) q (by omega) fun i x y => on i x (by omega))
      refine this.mono ?_
      have : (u-m)/lagN j.s+1 ≤ (n+1-m)/lagN j.s := by
        rw [← Nat.add_div_right _ pos]
        exact Nat.div_le_div_right (by omega)
      omega

/-- **A new claim has the age of a claim beside it**, which lives on for 41 dwells. -/
theorem Window.newborn_lives (W : Window j z a N) (early : highN j.s ≤ n+1) (nN : n+1 ≤ N) (k0 : 0 ≤ k) (kQ : k < j.s.Q)
    (old : ¬member j.A (pt j z k) (date a n)) (new : claim j z k (date a (n+1))) :
    ∃ u dir, u+lagN j.s ≤ n+1 ∧ n+1 ≤ u+highN j.s ∧ claim j z (mate k dir) (date a u) ∧
      rowAge j z a k (n+1) = rowAge j z a (mate k dir) u ∧
      (highN j.s ≤ u → ∀ i, u ≤ i → i ≤ u+41*highN j.s → i ≤ N → claim j z (mate k dir) (date a i)) := by
  have sw := next_date (j := j) (z := z) (k := k) (a := a) (n := n) (fun e => old (by
    unfold member; rw [←e]; exact new.1))
  obtain ⟨u,C⟩ := W.call_of (k := k) (n := n) (by omega) (by omega) early nN sw (.inr new.1)
  have S := C.spread
  obtain ⟨t,r,e⟩ := C.read
  obtain ⟨dir,G⟩ := W.grant_at k0 kQ nN old new r
  obtain ⟨_,mem,free,addr⟩ := donor_of W.fund G.born new.1
  have give := (G.born.issued new.1 (j.protocol W.fund).heal).2.2.1
  have cp := born_copy W.fund G.born new.1
  have same (x : ℤ) : j.A.h x t = j.A.h x (date a u) := congrFun e x
  have calm : (j.A.F (j.A.h (near j.A (pt j z k) dir) t)).dying.self = false := by
    have := give.2.2.2.2.2.2.1
    rw [← j.fields.actor]
    exact this
  unfold lateOrder member at free
  unfold member at mem
  rw [near_mate,same] at mem free addr cp calm
  have cu : claim j z (mate k dir) (date a u) := by
    refine ⟨mem,addr.trans ?_⟩
    have ck : (j.A.F (j.A.h (pt j z k) (date a (n+1)))).addr.val = k := new.2
    rw [ck]
    cases dir <;> simp only [mate,sign,Bool.false_eq_true,ite_false,ite_true]
    ring
  have r := claim_span cu
  exact ⟨u,dir,S.1,S.2.1,cu,cp.1,fun late i x y z' => W.lives r.1 r.2 late x y z' cu calm
    (W.quiet_of (Window.wide j.s) free y z')⟩

/-- The steps up to the date n, from the date s on. -/
def driftN (j : Stage p d) (s n : ℕ) : ℕ := (n-s)/lagN j.s+8

/-- **Every age comes from the first date.** -/
theorem Window.age_from (W : Window j z a N) (early : 2*highN j.s ≤ s) :
    ∀ n, s ≤ n → n ≤ N → ∀ k, claim j z k (date a n) →
      ∃ k', claim j z k' (date a s) ∧ nearly j.s.U (driftN j s n) (rowAge j z a k n) (rowAge j z a k' s) := by
  have pos := lag_pos j.s
  have slack := lag_slack j.s
  have rat := ratio j.s
  have grow {x y : ℕ} (h : x ≤ y) : driftN j s x ≤ driftN j s y := Nat.add_le_add_right (Nat.div_le_div_right (by omega)) _
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro sn nN k on
    rcases Nat.eq_or_lt_of_le sn with rfl|lt
    · exact ⟨k,on,nearly.refl ..⟩
    obtain ⟨n,rfl⟩ : ∃ n', n = n'+1 := ⟨n-1,by omega⟩
    have r := claim_span on
    have up {u : ℕ} (su : s ≤ u) (l : u+lagN j.s ≤ n+1) : driftN j s u+1 ≤ driftN j s (n+1) := by
      have : (u-s)/lagN j.s+1 ≤ (n+1-s)/lagN j.s := by
        rw [← Nat.add_div_right _ pos]
        exact Nat.div_le_div_right (by omega)
      unfold driftN; omega
    by_cases old : member j.A (pt j z k) (date a n)
    · have cn : claim j z k (date a n) := W.kept (k := k) (m := n) (n := n+1) (by omega) (by omega) (Nat.le_succ n) nN
        (fun i l h => by
          rcases Nat.lt_or_ge n i with q|q
          · rw [show i = n+1 by omega]; exact on.1
          · rwa [show i = n by omega]) on le_rfl (Nat.le_succ n)
      by_cases same : j.A.h (pt j z k) (date a (n+1)) = j.A.h (pt j z k) (date a n)
      · have e : rowAge j z a k (n+1) = rowAge j z a k n := by unfold rowAge; rw [same]
        obtain ⟨k',x,y⟩ := ih n (by omega) (by omega) (by omega) k cn
        rw [e]
        exact ⟨k',x,y.mono (grow (by omega))⟩
      obtain ⟨u,C⟩ := W.call_of (k := k) (n := n) (by omega) (by omega) (by omega) nN (next_date same) (.inl cn.1)
      have S := C.spread
      have un := C.lt
      have held (i : ℕ) (x : u ≤ i) (y : i ≤ n) : j.A.h (pt j z k) (date a i) = j.A.h (pt j z k) (date a u) := S.2.2.1 i x (by omega)
      have cu (i : ℕ) (x : u ≤ i) (y : i ≤ n) : claim j z k (date a i) := by
        have := cn
        unfold claim member Stage.markAt at this ⊢
        rwa [held i x y,← held n (by omega) le_rfl]
      have st := age_call C (cu u le_rfl (by omega)) on
      rcases Nat.lt_or_ge u s with q|q
      · refine ⟨k,cu s q.le (by omega),?_⟩
        have e : rowAge j z a k s = rowAge j z a k u := by unfold rowAge; rw [held s q.le (by omega)]
        rw [e]
        exact st.mono (by unfold driftN; exact (by omega : 1 ≤ 8).trans (Nat.le_add_left 8 _))
      · obtain ⟨k',x,y⟩ := ih u (by omega) q (by omega) k (cu u le_rfl (by omega))
        exact ⟨k',x,(st.trans y).mono (by have := up q S.1; omega)⟩
    · obtain ⟨u,dir,l1,l2,cu,e,alive⟩ := W.newborn_lives (by omega) nN r.1 r.2 old on
      rw [e]
      rcases Nat.lt_or_ge u s with q|q
      · have all (i : ℕ) (x : u ≤ i) (y : i ≤ s) := alive (by omega) i x (by omega) (by omega)
        refine ⟨_,all s q.le le_rfl,?_⟩
        refine (W.age_drift (by omega) q.le (by omega) all).symm.mono ?_
        have : (s-u)/lagN j.s ≤ 5 := by
          rw [Nat.div_le_iff_le_mul_add_pred pos]
          unfold lagN at pos ⊢
          omega
        unfold driftN
        generalize (s-u)/lagN j.s = x at *
        generalize (n+1-s)/lagN j.s = y at *
        omega
      · obtain ⟨k',x,y⟩ := ih u (by omega) q (by omega) _ cu
        exact ⟨k',x,y.mono (grow (by omega))⟩

/-- No claim of the date s has an age within M of the threshold A. -/
def clearAt (j : Stage p d) (z : ℤ) (a s A M : ℕ) : Prop := ∀ k, claim j z k (date a s) → rowAge j z a k s+M < A ∨ A+M < rowAge j z a k s

end
end Gacs.Paper.SteadyBirth
