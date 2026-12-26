module

public import Cont.Trace

/-! **A row with last moment contacts is complete or empty after a fixed time.** -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Erosion
open scoped Classical
noncomputable section

variable {Q : ℤ} {M D N : ℕ} {f : ℕ → Field} {hr hl : ℕ → ℤ → Prop} {T : ℕ → ℕ}

/-- Event h kills the partner of i across an open side, and its load is not higher. -/
def Bend (a : Field) (h : ℤ → Prop) (i : ℤ) : Prop :=
  h i ∧ ∃ z w, a.cell i = some z ∧ a.cell (i+1) = some w ∧ w.lev ≤ z.lev

/-- The two timers of cells, for their right sides. -/
structure Clocks (Q : ℤ) (M D : ℕ) (f : ℕ → Field) (h : ℕ → ℤ → Prop) (T : ℕ → ℕ) (N : ℕ) : Prop where
  wait : ∀ i t u, i < Q-1 → t ≤ u → u ≤ N → (∀ w, t ≤ w → w < u → Waiting (f w).view i ∧
    (w+1 < u → ¬Bend (f w) (h w) i)) → T u ≤ T t+M
  fall : ∀ i t u, i < Q-1 → t ≤ u → u ≤ N → (∀ w, t ≤ w → w < u → Struck (f w).view i ∧ (w+1 < u → ¬h w i)) →
    T u ≤ T t+D

def mirror (Q : ℤ) (h : ℤ → Prop) : ℤ → Prop := fun i => h (Q-1-i)

/-- A record of a whole row. -/
structure Record (Q : ℤ) (M D : ℕ) (f : ℕ → Field) (hr hl : ℕ → ℤ → Prop) (T : ℕ → ℕ) (N : ℕ) : Prop where
  sound : ∀ t ≤ N, Sound Q (f t).view
  act : ∀ t < N, Act Q (f t) (f (t+1)) (hr t) (hl t)
  right : Clocks Q M D f hr T N
  left : Clocks Q M D (fun t => (f t).flip Q) (fun t => mirror Q (hl t)) T N

theorem view_on {a : Field} {i : ℤ} : a.view.cell i ≠ none ↔ a.cell i ≠ none := by simp [Field.view]

theorem flip_view_sound {a : Field} (h : Sound Q a.view) : Sound Q (a.flip Q).view where
  low i on := by have := h.high (Q-1-i) (view_on.mpr (by simpa [Field.view,Field.flip] using on)); omega
  high i on := by have := h.low (Q-1-i) (view_on.mpr (by simpa [Field.view,Field.flip] using on)); omega
  left i l := by
    have := h.right (Q-2-i) l
    rw [show Q-2-i+1 = Q-1-i by ring] at this
    simpa [Field.view,Field.flip] using this
  right i l := by
    have := h.left (Q-2-i) l
    simpa [Field.view,Field.flip,show Q-1-(i+1) = Q-2-i by ring] using this
  load i z on := by
    simp only [Field.view,Field.flip,Option.map_eq_some_iff] at on
    obtain ⟨_,⟨w,p,rfl⟩,rfl⟩ := on
    exact h.load (Q-1-i) ⟨w.lev,w.right⟩ (by simp [Field.view,p])

theorem picks (N : ℕ) (so : ∀ t ≤ N, Sound Q (f t).view) (ev : ∀ t < N, Act Q (f t) (f (t+1)) (hr t) (hl t)) :
    ∀ j, 0 ≤ j → j < Q-1 → ¬(f N).link j → ∃ k : ℕ → ℤ, k N = j ∧
      (∀ t ≤ N, 0 ≤ k t ∧ k t < Q-1 ∧ ¬(f t).link (k t)) ∧
      ∀ t < N, Pick Q (f t) (f (t+1)) (k t) (k (t+1)) := by
  induction N with
  | zero =>
    intro j a b c
    exact ⟨fun _ => j,rfl,fun t h => by obtain rfl : t = 0 := by omega
                                        exact ⟨a,b,c⟩,fun t h => by omega⟩
  | succ N ih =>
    intro j a b c
    have s := so N (by omega)
    obtain ⟨i,pk⟩ := (ev N (by omega)).pick (fun i l => view_on.mp (s.left i l)) (fun i l => view_on.mp (s.right i l)) a b c
    obtain ⟨k,kN,k1,k2⟩ := ih (fun t h => so t (by omega)) (fun t h => ev t (by omega)) i pk.low pk.high pk.before
    refine ⟨fun t => if t = N+1 then j else k t,by simp,fun t h => ?_,fun t h => ?_⟩
    · by_cases e : t = N+1
      · subst e; simpa using ⟨a,b,c⟩
      · simpa [e] using k1 t (by omega)
    · by_cases e : t = N
      · subst e; simpa [kN] using pk
      · simpa [show t ≠ N+1 by omega,e] using k2 t (by omega)

section parts
variable {a : Field} {i m : ℤ} {h : ℤ → Prop}

theorem part_soft (b : Bend a h m) (mi : m ≤ i) :
    Soft Q (part a i) (part (a.flip Q) (Q-2-i)) (tip h i) m := by
  obtain ⟨h,z,w,p,q,l⟩ := b
  rcases mi.lt_or_eq with g|rfl
  · exact ⟨⟨h,mi⟩,⟨z.lev,z.right⟩,⟨w.lev,w.right⟩,part_some p mi,.inl (part_some q (by omega)),l⟩
  · exact ⟨⟨h,mi⟩,⟨z.lev,z.right⟩,⟨w.lev,w.left⟩,part_some p mi,.inr (by rw [facing,q]; rfl),l⟩

theorem part_open (br : ¬a.link i) (mi : m ≤ i) (h : ¬(part a i).link m) : ¬a.link m := by
  intro q
  rcases mi.lt_or_eq with g|rfl
  · exact h ⟨q,g⟩
  · exact br q

theorem part_waiting (br : ¬a.link i) (h : Waiting (part a i) m) : m ≤ i ∧ Waiting a.view m := by
  obtain ⟨z,hz,um,h⟩ := h
  obtain ⟨mi,w,p,rfl⟩ := part_val hz
  refine ⟨mi,_,by simp [Field.view,p],um,h.imp (part_open br mi) ?_⟩
  rintro ⟨v,hv,lt⟩
  obtain ⟨_,v',p',rfl⟩ := part_val hv
  exact ⟨⟨v'.lev,v'.right⟩,by simp [Field.view,p'],lt⟩

theorem part_struck (br : ¬a.link i) (h : Struck (part a i) m) : m ≤ i ∧ Struck a.view m := by
  obtain ⟨z,hz,um,h⟩ := h
  obtain ⟨mi,w,p,rfl⟩ := part_val hz
  exact ⟨mi,_,by simp [Field.view,p],um,part_open br mi h⟩

end parts

theorem Clocks.wait_part (C : Clocks Q M D f hr T N) {k : ℕ → ℤ} (k1 : ∀ t ≤ N, 0 ≤ k t ∧ k t < Q-1 ∧ ¬(f t).link (k t))
    (i : ℤ) (t u : ℕ) (tu : t ≤ u) (uN : u ≤ N) (h : ∀ w, t ≤ w → w < u → Waiting (part (f w) (k w)) i ∧
      (w+1 < u → ¬Soft Q (part (f w) (k w)) (part ((f w).flip Q) (Q-2-k w)) (tip (hr w) (k w)) i)) : T u ≤ T t+M := by
  rcases tu.lt_or_eq with l|l
  · refine C.wait i t u ?_ tu uN fun w a b => ?_
    · have := (part_waiting (k1 t (by omega)).2.2 (h t le_rfl l).1).1
      have := (k1 t (by omega)).2.1; omega
    · obtain ⟨p,q⟩ := part_waiting (k1 w (by omega)).2.2 (h w a b).1
      exact ⟨q,fun g y => (h w a b).2 g (part_soft y p)⟩
  · subst l; omega

theorem Clocks.fall_part (C : Clocks Q M D f hr T N) {k : ℕ → ℤ} (k1 : ∀ t ≤ N, 0 ≤ k t ∧ k t < Q-1 ∧ ¬(f t).link (k t))
    (i : ℤ) (t u : ℕ) (tu : t ≤ u) (uN : u ≤ N) (h : ∀ w, t ≤ w → w < u → Struck (part (f w) (k w)) i ∧
      (w+1 < u → ¬tip (hr w) (k w) i)) : T u ≤ T t+D := by
  rcases tu.lt_or_eq with l|l
  · refine C.fall i t u ?_ tu uN fun w a b => ?_
    · have := (part_struck (k1 t (by omega)).2.2 (h t le_rfl l).1).1
      have := (k1 t (by omega)).2.1; omega
    · obtain ⟨p,q⟩ := part_struck (k1 w (by omega)).2.2 (h w a b).1
      exact ⟨q,fun g y => (h w a b).2 g ⟨y,p⟩⟩
  · subst l; omega

/-- 90·Q chains, each of 221 mark times and deaths. -/
def wearTime (Q : ℤ) (M D : ℕ) : ℕ := (2*((top+2)*Q.toNat))*(221*(M+D))

theorem Record.duel (R : Record Q M D f hr hl T N) {k : ℕ → ℤ}
    (k1 : ∀ t ≤ N, 0 ≤ k t ∧ k t < Q-1 ∧ ¬(f t).link (k t))
    (k2 : ∀ t < N, Pick Q (f t) (f (t+1)) (k t) (k (t+1))) :
    Duel Q M D (fun t => part (f t) (k t)) (fun t => part ((f t).flip Q) (Q-2-k t))
      (fun t => tip (hr t) (k t)) (fun t => tip (mirror Q (hl t)) (Q-2-k t)) T N := by
  have r (i : ℤ) : Q-2-(Q-2-i) = i := by ring
  have k1' : ∀ t ≤ N, 0 ≤ Q-2-k t ∧ Q-2-k t < Q-1 ∧ ¬((f t).flip Q).link (Q-2-k t) := fun t h => by
    obtain ⟨p,q,w⟩ := k1 t h
    exact ⟨by omega,by omega,by simpa only [Field.flip,r] using w⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun t h => upto_sound (R.sound t h)
  · exact fun t h => upto_sound (flip_view_sound (R.sound t h))
  · intro t _ i j a b
    have := (part_on.mp a).1; have := (part_on.mp b).1; omega
  · exact fun t h i q => (R.act t h).meet (k2 t h) q
  · intro t h i q
    have := (R.act t h).flip.meet (k2 t h).flip q
    simpa only [flip_flip,r] using this
  · exact fun t h => (R.act t h).left (k2 t h)
  · intro t h
    have := (R.act t h).flip.left (k2 t h).flip
    simp only [flip_flip,r] at this
    exact this
  · exact fun i t u a b h => R.right.wait_part k1 i t u a b h
  · refine fun i t u a b h => R.left.wait_part k1' i t u a b fun w p q => ?_
    simpa only [flip_flip,r] using h w p q
  · exact fun i t u a b h => R.right.fall_part k1 i t u a b h
  · exact fun i t u a b h => R.left.fall_part k1' i t u a b h

/-- **After the wear time a row is complete or empty.** -/
theorem Record.complete_or_empty (R : Record Q M D f hr hl T N) (mono : Monotone T) (late : T 0+wearTime Q M D < T N) :
    (∀ j, 0 ≤ j → j < Q-1 → (f N).link j) ∨ ∀ i, (f N).cell i = none := by
  by_cases h : ∀ j, 0 ≤ j → j < Q-1 → (f N).link j
  · exact .inl h
  push Not at h
  obtain ⟨j,j0,jQ,br⟩ := h
  obtain ⟨k,kN,k1,k2⟩ := picks N R.sound R.act j j0 jQ br
  obtain ⟨p,q⟩ := (R.duel k1 k2).gone mono late
  refine .inr fun i => ?_
  by_contra on
  rcases le_or_gt i (k N) with l|l
  · exact part_on.mpr ⟨l,on⟩ (p i)
  · refine part_on.mpr ⟨?_,?_⟩ (q (Q-1-i))
    · omega
    · simpa [Field.flip] using on

end
end Gacs.Paper.SteadyBirth.Erosion
