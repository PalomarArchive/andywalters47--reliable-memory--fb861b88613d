module

public import Cont.Shortlife
public import Cont.Erode
public import Cont.Extinct

/-! The arms beside a row whose pitches may have begun a new period: the root counts only while it is still in the old period. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Ext
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {x o y : ℤ} {a N n m r g : ℕ} {t : Time} {D : Bool}

/-- **The arm cells above the gap are a climb**, with the root counted only while its age is more than Q. -/
theorem strip_high (gQ : j.s.Q < g) (sites : ∀ k : ℕ, k ≤ j.s.Q+1 → Site j (spot j o D (k:ℤ)) a N)
    (gap : ∀ m n, n ≤ N → onAt j o D a m n → ageAt j o D a m n ≠ g) :
    Climb (highN j.s) j.s.Q j.s.U N (aboveAt j o D g a) (ageAt j o D a) (oweAt j o D a)
      (fun n => rootAt j o D a n ∧ j.s.Q < ageAt j o D a 0 n) (oldIn j o D a)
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
        change j.s.Q < (j.data (spot j o D ((0:ℕ):ℤ)) (date a i)).repair.age.val
        have ne := gap 1 i iN on.1
        change (j.data (spot j o D ((1:ℕ):ℤ)) (date a i)).repair.age.val ≠ g at ne
        have low' : (j.data (spot j o D ((1:ℕ):ℤ)) (date a i)).repair.age.val+1 < j.s.U := low
        omega
  · have ne := gap k i iN q
    have own := h.2
    have : ¬g < ageAt j o D a k i := fun w => no ⟨q,w⟩
    omega
  · have own := h.2
    have : ¬j.s.Q < ageAt j o D a 0 i := fun w => no ⟨q,w⟩
    omega

/-- The ages at pitch 0 may be replaced where the root does not count. -/
theorem _root_.Gacs.Paper.SteadyBirth.Climb.recap {H Q U N : ℕ} {on : ℕ → ℕ → Prop} {age age' owe : ℕ → ℕ → ℕ} {root : ℕ → Prop}
    {old loose : ℕ → ℕ → Prop} (C : Climb H Q U N on age owe root old loose) (same : ∀ m n, 1 ≤ m → age' m n = age m n)
    (zero : ∀ n, root n → age' 0 n = age 0 n) : Climb H Q U N on age' owe root old loose := by
  have ne : ∀ m n, on m n → 1 ≤ m := fun m n h => by
    rcases Nat.eq_zero_or_pos m with e|e
    · subst e; exact (C.zero n h).elim
    · exact e
  refine ⟨C.zero,C.edge,fun m b c bc cN al => ?_,fun m n m1 Hn nN off new => ?_,C.fresh,fun m b c bc cN al e => ?_,
    fun m b c hb cN al e low => ?_,fun m b c off bc cN al e low => ?_,C.owes,fun m i m1 mQ iN h low o1 o2 o3 o4 => ?_,C.short,
    fun m b c bc cN al => ?_,fun m n h => ?_,fun m n nN off new => ?_,?_⟩
  · have := ne m b (al b le_rfl bc)
    rw [same m b this,same m c this]; exact C.mono m b c bc cN al
  · obtain ⟨s,i,i1,i2,wr,e⟩ := C.born m n m1 Hn nN off new
    refine ⟨s,i,i1,i2,wr,?_⟩
    rw [same m _ m1,← e]
    rcases wr with h|⟨e1,h⟩
    · exact same _ _ (ne _ _ h)
    · subst e1; exact zero i h
  · have := ne m b (al b le_rfl bc)
    rw [same m b this,same m c this] at e
    exact C.keep m b c bc cN al e
  · by_cases bc : b ≤ c
    · have := ne m b (al b le_rfl bc)
      rw [same m b this,same m c this] at e
      rw [same m c this] at low
      exact C.ticks m b c hb cN al e low
    · exact ⟨fun i x y => by omega,fun i x y => by omega⟩
  · have := ne m (b+1) (al (b+1) le_rfl bc)
    rw [same m (b+1) this,same m c this] at e
    rw [same m c this] at low
    exact C.sparks m b c off bc cN al e low
  · rw [same m i m1] at low o1 o2 o3 o4
    refine C.free m i m1 mQ iN h low o1 (fun q => ?_) (fun q => ?_) (fun e q => ?_)
    · have := o2 q; rwa [same _ _ (by omega)] at this
    · have := o3 q; rwa [same _ _ (ne _ _ q)] at this
    · have := o4 e q; rwa [zero i q] at this
  · have := ne m b (al b le_rfl (by omega))
    rw [same m b this]; exact C.burnt m b c bc cN al
  · rw [same m n (ne m n h)]; exact C.cap m n h
  · rw [same m _ (ne m _ new)]; exact C.young m n nN off new
  · obtain ⟨set,go,rest⟩ := C.gate
    refine ⟨set,fun m i m1 mQ iH iN h low o1 o2 o3 => ?_,fun m b c m1 mQ bH bc cN al => rest m b c m1 mQ bH bc cN fun i x y => ?_⟩
    · rw [same m i m1] at low
      refine go m i m1 mQ iH iN h low (fun q => ?_) (fun q => ?_) (fun e q => ?_)
      · have := o1 q; rwa [same _ _ (by omega)] at this
      · have := o2 q; rwa [same _ _ (ne _ _ q)] at this
      · have := o3 e q; rwa [zero i q] at this
    · obtain ⟨⟨h1,a1⟩,⟨h2,a2⟩,h3⟩ := al i x y
      rw [same m i m1] at a1
      rw [same _ i (ne _ _ h2)] at a2
      refine ⟨⟨h1,a1⟩,⟨h2,a2⟩,fun q => ?_⟩
      have := h3 q; rwa [same _ _ (by omega)] at this

end
end Gacs.Paper.SteadyBirth.Ext
