module

public import Cont.Shortopen
public import Cont.Tallarm
public import Cont.Youngrow
public import Cont.Tintage
public import Cont.Retired

/-! **The end of a parent row does not hold an old arm.** On a clean strip there is soon a date from which every claim of a row is low or
at the very last age, whatever conversions come. A cell at the last age holds nobody. So the old arm cells beyond the end of the
row climb and are gone, and later no channel cell of high age stands there: channel cells are born young. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Ext
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {o : ℤ} {a N n m r g : ℕ} {t : Time} {D : Bool}

/-- **The arm cells above the gap are a climb**, with the root counted only from the age g on. -/
theorem strip_end (sites : ∀ k : ℕ, k ≤ j.s.Q+1 → Site j (spot j o D (k:ℤ)) a N)
    (gap : ∀ m n, n ≤ N → onAt j o D a m n → ageAt j o D a m n ≠ g) :
    Climb (highN j.s) j.s.Q j.s.U N (aboveAt j o D g a) (ageAt j o D a) (oweAt j o D a)
      (fun n => rootAt j o D a n ∧ g ≤ ageAt j o D a 0 n) (oldIn j o D a)
      (looseIn j o D a) := by
  have C := strip sites
  have site : ∀ m n, onAt j o D a m n → Site j (spot j o D (m:ℤ)) a N := fun m n h =>
    sites m (by have := (wing_far h.1).2; have := h.2; omega)
  have fresh : ∀ m n, n+1 ≤ N → ¬aboveAt j o D g a m n → aboveAt j o D g a m (n+1) → ¬onAt j o D a m n := by
    intro m n nN off new on
    have s := (site m n on).single nN (wing_arm on.1) (wing_arm new.1.1)
    have e := gap m n (by omega) on
    have : ¬g < ageAt j o D a m n := fun h => off ⟨on,h⟩
    have := new.2
    unfold ageAt at *
    omega
  refine ⟨fun n h => C.zero n h.1,fun n h => C.edge n h.1,fun m b c bc cN al => C.mono m b c bc cN fun i x y => (al i x y).1,
    ?_,fun m n l nN h => C.fresh m n l nN h.1,fun m b c bc cN al => C.keep m b c bc cN fun i x y => (al i x y).1,
    fun m b c hb cN al => C.ticks m b c hb cN fun i x y => (al i x y).1,
    fun m b c off bc cN al => C.sparks m b c (fresh m b (by omega) off (al (b+1) le_rfl bc)) bc cN fun i x y => (al i x y).1,
    C.owes,?_,C.short,
    fun m b c bc cN al => C.burnt m b c bc cN fun i x y => (al i x y).1,fun m n h => C.cap m n h.1,
    fun m n nN off new => C.young m n nN (fresh m n nN off new) new.1,
    C.gate_sub (fun _ _ h => h.1) (fun m k i iN h low q no => ?_) fun m i h low q no => ?_⟩
  · intro m n m1 Hn nN off new
    obtain ⟨small,i,i1,i2,wr,same⟩ := C.born m n m1 Hn nN (fresh m n nN off new) new.1
    exact ⟨small,i,i1,i2,wr.imp (fun h => ⟨h,by rw [same]; exact new.2⟩) (fun ⟨e1,r⟩ => ⟨e1,r,by
      subst e1
      have := new.2
      have h0 : ageAt j o D a 0 i = ageAt j o D a 1 (n+1) := same
      omega⟩),same⟩
  · intro m i m1 mQ iN on low₂ _ outer inner rootc
    refine go_free low₂ fun dir => ?_
    have low : ageAt j o D a m i+1 < j.s.U := by omega
    have q1 : 1 ≤ j.s.Q := by have := two_le j; omega
    have pos : 0 < ageAt j o D a m i := by have := on.2; omega
    unfold looseAt
    intro sib
    have lay := layer_of sib pos low
    refine (?_ : ∀ dir, looseAt j (spot j o D (m:ℤ)) (date a i) dir) dir sib
    -- the neighbours which matter are above the gap as well
    refine fun dir' sib' => ?_
    have lay' := layer_of sib' pos low
    have own := on.2
    by_cases hd : dir' = D
    · subst hd
      rw [spot_out] at sib' lay' ⊢
      refine wing_loose q1 sib' on.1.1 (j.data _ _).core.property (j.data _ _).core.property low
        (fun c0 => absurd c0 (by unfold ageAt ageOf at pos; exact Nat.ne_of_gt pos))
        (fun _ yw (aw : away j.s dir' (j.data (spot j o dir' ((m+1:ℕ):ℤ)) (date a i)).repair.addr.val = _) => ?_)
        (fun h => absurd h (by cases dir' <;> simp))
      have on' : onAt j o dir' a (m+1) i := ⟨yw,by have := on.1.2; rw [aw,this]; push_cast; rfl⟩
      have ne := gap (m+1) i iN on'
      refine outer ⟨on',?_⟩
      unfold ageAt ageOf at own ne ⊢
      have l1 := lay'.1
      change (j.data (spot j o dir' (m:ℤ)) (date a i)).repair.age.val ≤
        (j.data (spot j o dir' ((m+1:ℕ):ℤ)) (date a i)).repair.age.val+1 at l1
      omega
    · have hd' : dir' = !D := by cases dir' <;> cases D <;> simp at hd ⊢
      subst hd'
      rw [spot_in m1] at sib' lay' ⊢
      refine wing_loose q1 sib' on.1.1 (j.data _ _).core.property (j.data _ _).core.property low
        (fun c0 => absurd c0 (by unfold ageAt ageOf at pos; exact Nat.ne_of_gt pos))
        (fun h => absurd h (by cases D <;> simp))
        (fun _ yk (aw : away j.s D (j.data (spot j o D ((m-1:ℕ):ℤ)) (date a i)).repair.addr.val =
          away j.s D (j.data (spot j o D (m:ℤ)) (date a i)).repair.addr.val-1) _ => ?_)
      rcases yk with yw|ym
      · have on' : onAt j o D a (m-1) i := ⟨yw,by have := on.1.2; omega⟩
        have ne := gap (m-1) i iN on'
        refine inner ⟨on',?_⟩
        unfold ageAt ageOf at own ne ⊢
        have l1 := lay'.1
        change (j.data (spot j o D (m:ℤ)) (date a i)).repair.age.val ≤
          (j.data (spot j o D ((m-1:ℕ):ℤ)) (date a i)).repair.age.val+1 at l1
        omega
      · have z : away j.s D (j.data (spot j o D ((m-1:ℕ):ℤ)) (date a i)).repair.addr.val = 0 := by
          rw [ym.2]; exact away_end j.s D
        have := on.1.2
        obtain rfl : m = 1 := by omega
        refine rootc rfl ⟨⟨ym.1,ym.2⟩,?_⟩
        unfold ageAt ageOf at own ⊢
        have l1 : (j.data (spot j o D ((1:ℕ):ℤ)) (date a i)).repair.age.val ≤
          (j.data (spot j o D ((0:ℕ):ℤ)) (date a i)).repair.age.val+1 := lay'.1
        have o1 : g < (j.data (spot j o D ((1:ℕ):ℤ)) (date a i)).repair.age.val := own
        change g ≤ (j.data (spot j o D ((0:ℕ):ℤ)) (date a i)).repair.age.val
        have ne := gap 1 i iN on.1
        change (j.data (spot j o D ((1:ℕ):ℤ)) (date a i)).repair.age.val ≠ g at ne
        have low' : (j.data (spot j o D ((1:ℕ):ℤ)) (date a i)).repair.age.val+1 < j.s.U := low
        omega
  · have ne := gap k i iN q
    have own := h.2
    have : ¬g < ageAt j o D a k i := fun w => no ⟨q,w⟩
    omega
  · have own := h.2
    have : ¬g ≤ ageAt j o D a 0 i := fun w => no ⟨q,w⟩
    omega

/-- **Above the gap the arms die out beside a root which is low or at the last age.** -/
theorem extinct_end (sites : ∀ k : ℕ, k ≤ j.s.Q+1 → Site j (spot j o D (k:ℤ)) a N)
    (gap : ∀ m n, n ≤ N → onAt j o D a m n → ageAt j o D a m n ≠ g)
    (calm : ∀ n, n ≤ N → rootAt j o D a n → ageAt j o D a 0 n < g ∨ ageAt j o D a 0 n+1 = j.s.U)
    (gU : g+1 < j.s.U) (m1 : 1 ≤ m) (mQ : m ≤ j.s.Q)
    (late : due j.s.Q (j.s.U-1-(g+1)) j.s.Q*highN j.s+264*(j.s.Q*highN j.s)+267*highN j.s ≤ n) (nN : n ≤ N) : ¬aboveAt j o D g a m n :=
  (strip_end sites gap).extinct (B0 := g+1) (fun _ _ _ h => h.2) (fun A n AU _ x h => by
    have := calm n x h.1
    have := h.2
    omega) gU m1 mQ late nN

end
end Gacs.Paper.SteadyBirth.Ext

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m g R s : ℕ} {lo : Time} {κ : ℕ → ℤ → Prop}

/-- **A band stays a band**, also with conversions. -/
theorem Tint.stays_banded (W : Tint j z a N κ) (early : highN j.s ≤ s)
    (pre : ∀ i, s ≤ i → i ≤ s+highN j.s → banded j z a g R i)
    (R1 : 1 ≤ R) (R2 : R < 2*j.s.Q) (fit : 2*(j.s.Q+liftN j g s N+1)+2*R+4 < j.s.U) :
    ∀ n, s ≤ n → n ≤ N → banded j z a (liftN j g s n) R n := by
  have H := highN_pos j
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro sn nN
  rcases Nat.lt_or_ge (s+highN j.s) n with nb|nb
  swap
  · exact (pre n sn nb).mono (Nat.le_add_right _ _)
  obtain ⟨n,rfl⟩ : ∃ n', n = n'+1 := ⟨n-1,by omega⟩
  intro k c
  obtain ⟨k0,kQ⟩ := claim_range c
  have small (u : ℕ) (uN : u ≤ N) : liftN j g s u ≤ liftN j g s N := Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _
  by_cases old : member j.A (pt j z k) (date a n)
  · have cn : claim j z k (date a n) := W.kept (k := k) (m := n) (n := n+1) (by omega) (by omega) (Nat.le_succ n) nN
      (fun i l h => by
        rcases Nat.lt_or_ge n i with q|q
        · rw [show i = n+1 by omega]; exact c.1
        · rwa [show i = n by omega]) c le_rfl (Nat.le_succ n)
    by_cases same : j.A.h (pt j z k) (date a (n+1)) = j.A.h (pt j z k) (date a n)
    · have e1 : rowAge j z a k (n+1) = rowAge j z a k n := by unfold rowAge; rw [same]
      rw [e1]
      exact ((ih n (by omega) (by omega) (by omega)).mono (Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _)) k cn
    obtain ⟨u,C⟩ := W.call_of (k := k) (n := n) (by omega) (by omega) (by omega) nN (next_date same) (.inl old)
    have S := C.spread
    have un := C.lt
    have held : j.A.h (pt j z k) (date a n) = j.A.h (pt j z k) (date a u) := S.2.2.1 n (by omega) (by omega)
    have cu : claim j z k (date a u) := by
      unfold claim member Stage.markAt at cn ⊢
      rwa [held] at cn
    have G := band_call k0 kQ C cu c (g := liftN j g s u) (by have := small u (by omega); omega) R1 (by omega)
      (ih u (by omega) (by omega) (by omega))
    have up := lift_step (j := j) (g := g) (show s ≤ u by omega) S.1
    exact G.1.imp (fun h => by push_cast at h; omega) id
  · rcases W.arrives (by omega) nN k0 kQ old c with e|⟨u,dir,l1,l2,cu,e1,_⟩
    · have := abs_nonneg (k-center j.s)
      exact .inl (by rw [e]; push_cast; omega)
    have lg := lag_pos j.s
    have G := (ih u (by omega) (by omega) (by omega)) _ cu
    have up := lift_step (j := j) (g := g) (show s ≤ u by omega) l1
    rw [e1]
    have hk := abs_cases (k-center j.s)
    have hm := abs_cases (mate k dir-center j.s)
    have near : |mate k dir-center j.s| ≤ |k-center j.s|+1 := by
      unfold mate at hm ⊢
      cases dir <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hm ⊢ <;> omega
    exact G.imp (fun h => by omega) id

theorem stepIn.near {U x y : ℕ} (h : stepIn U x y) : nearly U 1 x y := by
  rcases h with h|⟨h,h'⟩
  · exact ⟨(x:ℤ)-y,0,by rw [abs_le]; omega,by ring⟩
  · exact ⟨1,-1,by simp,by subst h; push_cast; omega⟩

/-- **The ages of a whole row** are near the age of its centre. -/
theorem whole.near (w : whole j z a n) (D : ℕ) : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → |k-center j.s| ≤ D →
    nearly j.s.U D (rowAge j z a k n) (rowAge j z a (center j.s) n) := by
  induction D with
  | zero =>
    intro k _ _ h
    have := abs_cases (k-center j.s)
    rw [show k = center j.s by omega]
    exact nearly.refl ..
  | succ D ih =>
    intro k k0 kQ h
    have := abs_cases (k-center j.s)
    have two := two_le j
    have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
    rcases lt_trichotomy k (center j.s) with q|q|q
    · have pr := (pair_ages (w k (by omega) (by omega))).1 q
      have := abs_cases (k+1-center j.s)
      exact (pr.near.symm.trans (ih (k+1) (by omega) (by omega) (by omega))).mono (by omega)
    · subst q; exact nearly.refl ..
    · have pr := (pair_ages (w (k-1) (by omega) (by omega))).2 (by omega)
      rw [sub_add_cancel] at pr
      have := abs_cases (k-1-center j.s)
      exact (pr.near.symm.trans (ih (k-1) (by omega) (by omega) (by omega))).mono (by omega)

/-- The dates in which old arms die beside a calm end. -/
def spanN (j : Stage p d) : ℕ := 1800000000000*(j.s.Q*highN j.s)

/-- The claims of the row are low, or at the very last age. -/
def calmRow (j : Stage p d) (z : ℤ) (a n : ℕ) : Prop := ∀ k, claim j z k (date a n) →
  rowAge j z a k n+13300000000*j.s.Q ≤ j.s.U ∨ rowAge j z a k n+1 = j.s.U

theorem span_count (j : Stage p d) {n : ℕ} (h : n ≤ spanN j) : n/lagN j.s ≤ 9000000000000*j.s.Q := by
  have := lag_count j (n := n) (q := 1800000000000*j.s.Q) (h.trans (by unfold spanN; rw [Nat.mul_assoc]))
  omega

/-- **From a low band on the row is calm.** -/
theorem Clean.calm_of_band (C : Clean j z a N) (K : 4096 ≤ j.s.plan.K) (early : highN j.s ≤ s) (fitN : s+spanN j ≤ N)
    (low : 4*g ≤ j.s.U+100*j.s.Q) (pre : ∀ i, s ≤ i → i ≤ s+highN j.s → banded j z a g 1 i) :
    ∀ n, s ≤ n → n ≤ s+spanN j → calmRow j z a n := by
  have size := (period_size C.fund K).1
  have two := two_le j
  have W := (C.part (m := 0) (n := s+spanN j) (by omega)).loose
  have lift (n : ℕ) (h : n ≤ s+spanN j) : liftN j g s n ≤ g+9000000000000*j.s.Q :=
    Nat.add_le_add_left (span_count j (by omega)) g
  have B := W.stays_banded (s := s) (g := g) (R := 1) early pre le_rfl (by omega) (by have := lift _ le_rfl; omega)
  intro n sn nN k c
  have rg := claim_range c
  have l := lift n nN
  have hk := abs_cases (k-center j.s)
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  have top := age_top j z a k n
  rcases B n sn nN k c with h|h
  · left
    change (rowAge j z a k n:ℤ) ≤ _ at h
    omega
  · right
    change j.s.U ≤ rowAge j z a k n+1 at h
    omega

end
end Gacs.Paper.SteadyBirth
