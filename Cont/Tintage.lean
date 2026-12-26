module

public import Cont.Tintrow

/-! **The ages of a row with conversions.** Every age comes from an age of the first date or from the age 0 of a conversion. So a band
of ages between two thresholds is a class in the sense of `Tint`, while other claims are made by conversions. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m u w u' w' b e s A B M : ℕ} {t v : Time} {dir : Bool} {κ : ℕ → ℤ → Prop}

/-- **The ages of a claim along the dates.** -/
theorem Tint.age_drift (W : Tint j z a N κ) (early : highN j.s ≤ m+1) (mn : m ≤ n) (nN : n ≤ N)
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

/-- One date of a claim. -/
theorem Tint.age_next (W : Tint j z a N κ) (early : highN j.s ≤ n+1) (nN : n+1 ≤ N) (cn : claim j z k (date a n))
    (cn' : claim j z k (date a (n+1))) : nearly j.s.U 1 (rowAge j z a k (n+1)) (rowAge j z a k n) := by
  have r := claim_span cn
  by_cases same : j.A.h (pt j z k) (date a (n+1)) = j.A.h (pt j z k) (date a n)
  · have e : rowAge j z a k (n+1) = rowAge j z a k n := by unfold rowAge; rw [same]
    rw [e]; exact nearly.refl ..
  obtain ⟨u,C⟩ := W.call_of (k := k) (n := n) (by omega) (by omega) (by omega) nN (next_date same) (.inl cn.1)
  have S := C.spread
  have un := C.lt
  have held : j.A.h (pt j z k) (date a n) = j.A.h (pt j z k) (date a u) := S.2.2.1 n (by omega) (by omega)
  have cu : claim j z k (date a u) := by
    have := cn
    unfold claim member Stage.markAt at this ⊢
    rwa [← held]
  have e : rowAge j z a k n = rowAge j z a k u := by unfold rowAge; rw [held]
  rw [e]
  exact age_call C cu cn'

/-- A cell which becomes a claim was latent, or it was an arm and has age 0 now. -/
theorem made_zero {t v : Time} (r : PhysicalRead j.A (pt j z k) t v) (dark : ¬member j.A (pt j z k) t) (new : claim j z k v) :
    (j.A.F (j.A.h (pt j z k) t)).kind = .latent ∨ (j.A.F (j.A.h (pt j z k) v)).age.val = 0 := by
  have f := j.physical (atTime j.A.h t) (pt j z k) _ r.called
  have nl : (j.A.F (j.A.h (pt j z k) v)).kind.live := by
    rw [show (j.A.F (j.A.h (pt j z k) v)).kind = .member from new.1]; trivial
  by_cases live : (j.A.F (j.A.h (pt j z k) t)).kind.live
  · right
    rcases (f.survivor live nl).2 with ⟨_,eq⟩|⟨_,_,eq⟩
    · have head := congrArg Head.kind (f.head nl.1)
      rw [eq] at head
      exact (dark (head.symm.trans new.1)).elim
    · have head := congrArg (fun q : Head _ => q.age.val) (f.head nl.1)
      rw [eq] at head
      exact head
  left
  by_contra other
  have vac : (j.A.F (j.A.h (pt j z k) t)).kind = .vac := by
    by_contra q
    exact live ⟨q,other⟩
  have := (f.canonical vac nl.1).1
  have this : (j.A.F (j.A.h (pt j z k) v)).kind = .latent := this
  rw [show (j.A.F (j.A.h (pt j z k) v)).kind = .member from new.1] at this
  exact Kind.noConfusion this

/-- **A new claim has age 0 or the age of a claim beside it**, which lives on for 41 dwells. -/
theorem Tint.arrives (W : Tint j z a N κ) (early : highN j.s ≤ n+1) (nN : n+1 ≤ N) (k0 : 0 ≤ k) (kQ : k < j.s.Q)
    (old : ¬member j.A (pt j z k) (date a n)) (new : claim j z k (date a (n+1))) :
    rowAge j z a k (n+1) = 0 ∨ ∃ u dir, u+lagN j.s ≤ n+1 ∧ n+1 ≤ u+highN j.s ∧ claim j z (mate k dir) (date a u) ∧
      rowAge j z a k (n+1) = rowAge j z a (mate k dir) u ∧
      (highN j.s ≤ u → ∀ i, u ≤ i → i ≤ u+41*highN j.s → i ≤ N → claim j z (mate k dir) (date a i)) := by
  have sw := next_date (j := j) (z := z) (k := k) (a := a) (n := n) (fun e => old (by
    unfold member; rw [←e]; exact new.1))
  obtain ⟨u,C⟩ := W.call_of (k := k) (n := n) (by omega) (by omega) early nN sw (.inr new.1)
  have S := C.spread
  have un := C.lt
  obtain ⟨t,r,e⟩ := C.read
  have same (x : ℤ) : j.A.h x t = j.A.h x (date a u) := congrFun e x
  have dark : ¬member j.A (pt j z k) t := by
    intro h
    apply old
    unfold member at h ⊢
    rwa [same,← S.2.2.1 n (by omega) (by omega)] at h
  have nl : (j.A.F (j.A.h (pt j z k) (date a (n+1)))).kind.live := by
    rw [show (j.A.F (j.A.h (pt j z k) (date a (n+1)))).kind = .member from new.1]; trivial
  rcases made_zero r dark new with latent|zero
  swap
  · exact .inl zero
  right
  have live : ¬(j.A.F (j.A.h (pt j z k) t)).kind.live := by rw [latent]; decide
  have held : Gap15.holdsUntil j.A (pt j z k) t (date a (n+1)) := fun _ h => r.held _ h.1 h.2
  have m₀ : (atCell j.A ⟨pt j z k,date a (n+1)⟩).kind = .member := new.1
  obtain ⟨dir,g⟩ := ((j.table W.fund).inward r.called held live nl (Or.inr m₀)).resolve_left (by simp [m₀])
  obtain ⟨_,mem,free,addr⟩ := donor_of W.fund g new.1
  have give := (g.issued new.1 (j.protocol W.fund).heal).2.2.1
  have cp := born_copy W.fund g new.1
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

/-- **Every age comes from the first date or from a conversion.** -/
theorem Tint.age_from (W : Tint j z a N κ) (early : 2*highN j.s ≤ s) :
    ∀ n, s ≤ n → n ≤ N → ∀ k, claim j z k (date a n) →
      ∃ x, (x = 0 ∨ ∃ k', claim j z k' (date a s) ∧ x = rowAge j z a k' s) ∧ nearly j.s.U (driftN j s n) (rowAge j z a k n) x := by
  have pos := lag_pos j.s
  have slack := lag_slack j.s
  have rat := ratio j.s
  have grow {x y : ℕ} (h : x ≤ y) : driftN j s x ≤ driftN j s y := Nat.add_le_add_right (Nat.div_le_div_right (by omega)) _
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro sn nN k on
    rcases Nat.eq_or_lt_of_le sn with rfl|lt
    · exact ⟨_,.inr ⟨k,on,rfl⟩,nearly.refl ..⟩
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
      · refine ⟨_,.inr ⟨k,cu s q.le (by omega),rfl⟩,?_⟩
        have e : rowAge j z a k s = rowAge j z a k u := by unfold rowAge; rw [held s q.le (by omega)]
        rw [e]
        exact st.mono (by unfold driftN; exact (by omega : 1 ≤ 8).trans (Nat.le_add_left 8 _))
      · obtain ⟨k',x,y⟩ := ih u (by omega) q (by omega) k (cu u le_rfl (by omega))
        exact ⟨k',x,(st.trans y).mono (by have := up q S.1; omega)⟩
    · rcases W.arrives (by omega) nN r.1 r.2 old on with e|⟨u,dir,l1,l2,cu,e,alive⟩
      · exact ⟨0,.inl rfl,by rw [e]; exact nearly.refl ..⟩
      rw [e]
      rcases Nat.lt_or_ge u s with q|q
      · have all (i : ℕ) (x : u ≤ i) (y : i ≤ s) := alive (by omega) i x (by omega) (by omega)
        refine ⟨_,.inr ⟨_,all s q.le le_rfl,rfl⟩,?_⟩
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

/-- A row on tested ground, without any class. -/
theorem Clean.loose (C : Clean j z a N) : Tint j z a N fun _ _ => False where
  fund := C.fund
  warm := C.warm
  tests := C.tests
  graft _ _ _ _ _ _ _ _ _ h := h.elim
  pure _ _ _ _ _ h := h.elim
  link _ _ := Iff.rfl
  keep _ _ _ := Iff.rfl
  off _ _ := id

/-- A contact of a member with a cell of another kind on an inner side: the member stands near the end of the period. -/
theorem late_partner {t : Time} (c : claim j z k t) (inner : ¬endCell dir (j.A.F (j.A.h (pt j z k) t)).toHead)
    (hit : j.contact (pt j z k) dir t) (other : ¬member j.A (Gap15.near j.A (pt j z k) dir) t) :
    (j.A.F (j.A.h (pt j z k) t)).age.val = 0 ∨ j.s.U ≤ (j.A.F (j.A.h (pt j z k) t)).age.val+2 := by
  have hit' : siblings (atCell j.A ⟨pt j z k,t⟩) (atCell j.A ⟨Gap15.near j.A (pt j z k) dir,t⟩) dir := hit
  have lt : (j.A.F (j.A.h (Gap15.near j.A (pt j z k) dir) t)).age.val < j.s.U := (j.data _ t).repair.age.isLt
  have last : (j.A.F (j.A.h (Gap15.near j.A (pt j z k) dir) t)).age.val = j.s.U-1 := by
    by_contra ne
    exact Seventeen.missed (Control.legal_actor (j.cell (j.A.h (pt j z k) t)))
      (Control.legal_actor (j.cell (j.A.h (Gap15.near j.A (pt j z k) dir) t))) c.1 other
      (show (j.A.F (j.A.h (Gap15.near j.A (pt j z k) dir) t)).age.val < j.s.U-1 by omega) inner hit'
  obtain ⟨_,_,w,_,_⟩ := hit'
  have key : consistentTime (atCell j.A ⟨pt j z k,t⟩) (atCell j.A ⟨Gap15.near j.A (pt j z k) dir,t⟩) := by
    rcases w with w|w
    · exact .inl w.1
    · exact .inr w.crossing
  have q0 : (atCell j.A ⟨pt j z k,t⟩).age.val = (j.A.F (j.A.h (pt j z k) t)).age.val := rfl
  have q1 : (atCell j.A ⟨Gap15.near j.A (pt j z k) dir,t⟩).age.val = (j.A.F (j.A.h (Gap15.near j.A (pt j z k) dir) t)).age.val := rfl
  have eU : (atLevel p.base j.n).U = j.s.U := rfl
  rw [last] at q1
  rw [← q0]
  unfold consistentTime common straddle Thirteen.ahead Thirteen.layer cutPair at key
  rw [q1] at key
  generalize (atCell j.A ⟨pt j z k,t⟩).age.val = x at *
  have := two_le j
  omega

/-- **The ages between two thresholds are a class**, also while other claims are made by conversions. -/
theorem Clean.band {L : ℕ} (C : Clean j z a (s+L)) (early : 2*highN j.s ≤ s) (M1 : L/lagN j.s+11 ≤ M) (A1 : M < A) (AB : A ≤ B)
    (BU : B+M < j.s.U) (cA : clearAt j z a s A M) (cB : clearAt j z a s B M) :
    Tint j z (a+s) L fun n k => A ≤ rowAge j z (a+s) k n ∧ rowAge j z (a+s) k n < B := by
  have W := C.loose
  have ra (k : ℤ) (n : ℕ) : rowAge j z (a+s) k n = rowAge j z a k (s+n) := by unfold rowAge; rw [date_shift]
  have key (n : ℕ) (nN : n ≤ L) (k : ℤ) (on : claim j z k (date a (s+n))) :
      (rowAge j z a k (s+n)+1 < A ∨ (A+1 < rowAge j z a k (s+n) ∧ rowAge j z a k (s+n)+1 < B) ∨ B+1 < rowAge j z a k (s+n)) ∧
        rowAge j z a k (s+n) < j.s.U := by
    obtain ⟨x,hx,h⟩ := W.age_from early (s+n) (by omega) (by omega) k on
    have le : driftN j s (s+n) ≤ L/lagN j.s+8 := Nat.add_le_add_right (Nat.div_le_div_right (by omega)) _
    have x1 : rowAge j z a k (s+n) < j.s.U := (j.A.F (j.A.h (pt j z k) (date a (s+n)))).age.isLt
    have x2 : x < j.s.U ∧ (x+M < A ∨ A+M < x) ∧ (x+M < B ∨ B+M < x) := by
      rcases hx with rfl|⟨k',c,rfl⟩
      · omega
      · exact ⟨(j.A.F (j.A.h (pt j z k') (date a s))).age.isLt,cA k' c,cB k' c⟩
    obtain ⟨t,t1,t2,h⟩ := h.cases x1 x2.1 (by omega)
    refine ⟨?_,x1⟩
    omega
  simp only [ra]
  refine ⟨C.fund,by have := C.warm; omega,fun k k0 kQ v l h => ?_,fun k k0 kQ u n nN r old new hc => ?_,
    fun k dir n nN c hc inner hit => ?_,fun {n k} nN t => ?_,fun {n k} nN x y => ?_,fun {n k} nN r h => ?_⟩
  · rw [date_shift] at l h
    exact C.tests k k0 kQ v ((date_le.mpr (by omega)).trans l) (h.trans (date_le.mpr (by omega)))
  · refine (made_zero r old new).resolve_right fun e => ?_
    rw [date_shift] at e
    have e : rowAge j z a k (s+n) = 0 := e
    have hc : A ≤ rowAge j z a k (s+n) ∧ rowAge j z a k (s+n) < B := hc
    omega
  · by_contra other
    rw [date_shift] at c inner hit other
    have q := late_partner c inner hit other
    change rowAge j z a k (s+n) = 0 ∨ j.s.U ≤ rowAge j z a k (s+n)+2 at q
    have hc : A ≤ rowAge j z a k (s+n) ∧ rowAge j z a k (s+n) < B := hc
    have := key n nN k c
    omega
  · have t : touch j z a (s+n) k := by
      unfold touch at t ⊢
      rwa [date_shift] at t
    have x := key n nN k t.1
    have y := key n nN (k+1) t.2.1
    have pa := pair_ages t
    unfold stepIn at pa
    rcases lt_or_ge k (center j.s) with g|g
    · have := pa.1 g; omega
    · have := pa.2 g; omega
  · rw [date_shift] at x y
    have kx := key n (by omega) k x
    have ky := key (n+1) (by omega) k y
    obtain ⟨t,t1,t2,h⟩ := (W.age_next (n := s+n) (by omega) (by omega) x y).cases ky.2 kx.2 (by omega)
    have e : rowAge j z a k (s+(n+1)) = rowAge j z a k (s+n+1) := rfl
    rw [e] at ky ⊢
    omega
  · rw [date_shift] at r
    have := r.2.1.1
    change rowAge j z a k (s+n) = j.s.U-1 at this
    have := two_le j
    omega

end
end Gacs.Paper.SteadyBirth
