module

public import Cont.Fore

/-! The duel along a gap which is followed forward, and the cost of an odd event. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Erosion
open scoped Classical
noncomputable section

variable {Q : ℤ} {M D N n : ℕ} {a c : Field} {hr hl : ℤ → Prop} {i j k : ℤ}

theorem Gauge.flip (g : Gauge Q a i j) : Gauge Q (a.flip Q) (Q-2-i) (Q-2-j) := by
  refine ⟨by have := g.high; omega,by have := g.low; omega,?_,fun m x y => ?_⟩
  · simpa only [Field.flip,show Q-2-(Q-2-j) = j by ring] using g.before
  · simp only [Field.flip,Option.map_eq_none_iff]
    exact g.free _ (by omega) (by omega)

/-- Both names give the same row on the left. -/
theorem Gauge.part (g : Gauge Q a i j) (h : Tidy Q a) : Erosion.part a i = Erosion.part a j := by
  have side (m : ℤ) (on : a.cell m ≠ none) : m ≤ i ↔ m ≤ j := by
    constructor <;> intro q <;> by_contra r <;> exact on (g.free m (by omega) (by omega))
  have cut (p : ℤ → Prop) (l : ∀ m, p m → a.cell m ≠ none ∧ a.cell (m+1) ≠ none) (m : ℤ) : p m ∧ m < i ↔ p m ∧ m < j :=
    and_congr_right fun q => by have := side (m+1) (l m q).2; omega
  unfold Erosion.part upto
  congr 1
  · funext m
    by_cases on : a.view.cell m = none
    · simp [on]
    · have := side m (view_on.mp on)
      simp only [this]
  · funext m; exact propext (cut a.link (fun m q => ⟨h.left m q,h.right m q⟩) m)
  · funext m; exact propext (cut a.gave h.gave m)

theorem Act.hears (st : Act Q a c hr hl) : (∀ m, hr m → a.cell m ≠ none) ∧ ∀ m, hl m → a.cell m ≠ none := by
  cases st with
  | die _ _ r l _ _ _ _ _ _ _ _ _ _ _ => exact ⟨fun m q => (r m q).2.1,fun m q => (l m q).2.1⟩
  | _ => constructor <;> intro m q <;> exfalso <;> simp_all

theorem Gauge.tip {h : ℤ → Prop} (g : Gauge Q a i j) (on : ∀ m, h m → a.cell m ≠ none) : Erosion.tip h i = Erosion.tip h j := by
  funext m
  refine propext (and_congr_right fun q => ?_)
  constructor <;> intro x <;> by_contra r <;> exact on m q (g.free m (by omega) (by omega))

/-- The gap j after the event comes from the gap i before it. -/
def Next (Q : ℤ) (a c : Field) (i j : ℤ) : Prop := ∃ i', Gauge Q a i i' ∧ Pick Q a c i' j

variable {f : ℕ → Field} {r l : ℕ → ℤ → Prop} {T : ℕ → ℕ}

/-- The conditions at all dates of a record. -/
structure Base (Q : ℤ) (M D : ℕ) (f : ℕ → Field) (hr hl : ℕ → ℤ → Prop) (T : ℕ → ℕ) (N : ℕ) : Prop where
  tidy : ∀ t ≤ N, Tidy Q (f t)
  load : ∀ t ≤ N, ∀ i z, (f t).cell i = some z → z.lev ≤ top
  right : Clocks Q M D f hr T N
  left : Clocks Q M D (fun t => (f t).flip Q) (fun t => mirror Q (hl t)) T N

theorem Base.sound (B : Base Q M D f r l T N) {t : ℕ} (tN : t ≤ N) : Sound Q (f t).view := by
  have h := B.tidy t tN
  refine ⟨fun i o => h.low i (view_on.mp o),fun i o => h.high i (view_on.mp o),
    fun i o => view_on.mpr (h.left i o),fun i o => view_on.mpr (h.right i o),fun i z o => ?_⟩
  simp only [Field.view,Option.map_eq_some_iff] at o
  obtain ⟨w,p,rfl⟩ := o; exact B.load t tN i w p

theorem Clocks.shift {h : ℕ → ℤ → Prop} (C : Clocks Q M D f h T N) {s n : ℕ} (sn : s+n ≤ N) :
    Clocks Q M D (fun t => f (s+t)) (fun t => h (s+t)) (fun t => T (s+t)) n where
  wait i t u iQ tu un all := C.wait i (s+t) (s+u) iQ (by omega) (by omega) fun w x y => by
    obtain ⟨w,rfl⟩ : ∃ v, w = s+v := ⟨w-s,by omega⟩
    obtain ⟨p,q⟩ := all w (by omega) (by omega)
    exact ⟨p,fun g => q (by omega)⟩
  fall i t u iQ tu un all := C.fall i (s+t) (s+u) iQ (by omega) (by omega) fun w x y => by
    obtain ⟨w,rfl⟩ : ∃ v, w = s+v := ⟨w-s,by omega⟩
    obtain ⟨p,q⟩ := all w (by omega) (by omega)
    exact ⟨p,fun g => q (by omega)⟩

theorem Base.shift (B : Base Q M D f r l T N) {s n : ℕ} (sn : s+n ≤ N) :
    Base Q M D (fun t => f (s+t)) (fun t => r (s+t)) (fun t => l (s+t)) (fun t => T (s+t)) n where
  tidy t h := B.tidy _ (by omega)
  load t h := B.load _ (by omega)
  right := B.right.shift sn
  left := B.left.shift sn

theorem Base.duel (B : Base Q M D f r l T N) (act : ∀ t < N, Act Q (f t) (f (t+1)) (r t) (l t)) {k : ℕ → ℤ}
    (k1 : ∀ t ≤ N, 0 ≤ k t ∧ k t < Q-1 ∧ ¬(f t).link (k t))
    (k2 : ∀ t < N, Next Q (f t) (f (t+1)) (k t) (k (t+1))) :
    Duel Q M D (fun t => part (f t) (k t)) (fun t => part ((f t).flip Q) (Q-2-k t))
      (fun t => tip (r t) (k t)) (fun t => tip (mirror Q (l t)) (Q-2-k t)) T N := by
  have e (i : ℤ) : Q-2-(Q-2-i) = i := by ring
  have k1' : ∀ t ≤ N, 0 ≤ Q-2-k t ∧ Q-2-k t < Q-1 ∧ ¬((f t).flip Q).link (Q-2-k t) := fun t h => by
    obtain ⟨p,q,w⟩ := k1 t h
    exact ⟨by omega,by omega,by simpa only [Field.flip,e] using w⟩
  have same (t : ℕ) (h : t < N) : ∃ i', Pick Q (f t) (f (t+1)) i' (k (t+1)) ∧ part (f t) (k t) = part (f t) i' ∧
      part ((f t).flip Q) (Q-2-k t) = part ((f t).flip Q) (Q-2-i') ∧ tip (r t) (k t) = tip (r t) i' ∧
      tip (mirror Q (l t)) (Q-2-k t) = tip (mirror Q (l t)) (Q-2-i') := by
    obtain ⟨i',g,pk⟩ := k2 t h
    have td := B.tidy t h.le
    have on := (act t h).hears
    exact ⟨i',pk,g.part td,g.flip.part td.flip,g.tip on.1,
      g.flip.tip (h := mirror Q (l t)) fun m q => by simpa [Field.flip] using on.2 _ q⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun t h => upto_sound (B.sound h)
  · exact fun t h => upto_sound (flip_view_sound (B.sound h))
  · intro t _ i j a b
    have := (part_on.mp a).1; have := (part_on.mp b).1; omega
  · intro t h i q
    obtain ⟨i',pk,e1,e2,e3,_⟩ := same t h
    simp only [e1,e2,e3] at q ⊢
    exact (act t h).meet pk q
  · intro t h i q
    obtain ⟨i',pk,e1,e2,_,e4⟩ := same t h
    simp only [e1,e2,e4] at q ⊢
    have := (act t h).flip.meet pk.flip q
    simpa only [flip_flip,e] using this
  · intro t h
    obtain ⟨i',pk,e1,e2,e3,_⟩ := same t h
    simp only [e1,e2,e3]
    exact (act t h).left pk
  · intro t h
    obtain ⟨i',pk,e1,e2,_,e4⟩ := same t h
    simp only [e1,e2,e4]
    have := (act t h).flip.left pk.flip
    simp only [flip_flip,e] at this
    exact this
  · exact fun i t u a b h => B.right.wait_part k1 i t u a b h
  · refine fun i t u a b h => B.left.wait_part k1' i t u a b fun w p q => ?_
    simpa only [flip_flip,e] using h w p q
  · exact fun i t u a b h => B.right.fall_part k1 i t u a b h
  · exact fun i t u a b h => B.left.fall_part k1' i t u a b h

/-- Follow a gap until it closes or until the end. -/
theorem trail (td : ∀ t ≤ N, Tidy Q (f t)) (act : ∀ t < N, Act Q (f t) (f (t+1)) (r t) (l t))
    (i0 : 0 ≤ i) (iQ : i < Q-1) (br : ¬(f 0).link i) (n : ℕ) (nN : n ≤ N) :
    ∃ u ≤ n, ∃ k : ℕ → ℤ, k 0 = i ∧ (∀ t ≤ u, 0 ≤ k t ∧ k t < Q-1 ∧ ¬(f t).link (k t)) ∧
      (∀ t < u, Next Q (f t) (f (t+1)) (k t) (k (t+1)) ∧ gaps Q (f (t+1)) ≤ gaps Q (f t)) ∧
      (u = n ∨ (u < n ∧ Shut Q (f u) (k u) ∧ gaps Q (f (u+1))+1 ≤ gaps Q (f u))) := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun _ => i,rfl,fun t h => by obtain rfl : t = 0 := by omega
                                                         exact ⟨i0,iQ,br⟩,fun t h => by omega,.inl rfl⟩
  | succ n ih =>
    obtain ⟨u,un,k,k0,k1,k2,e⟩ := ih (by omega)
    rcases e with rfl|⟨lt,s⟩
    swap
    · exact ⟨u,by omega,k,k0,k1,k2,.inr ⟨by omega,s⟩⟩
    obtain ⟨p,q,w⟩ := k1 u le_rfl
    rcases (act u (by omega)).fore (td u (by omega)) (td (u+1) (by omega)) p q w with ⟨⟨i',j,g,pk⟩,c⟩|s
    · refine ⟨u+1,le_rfl,fun t => if t = u+1 then j else k t,by simpa using k0,fun t h => ?_,fun t h => ?_,.inl rfl⟩
      · by_cases e : t = u+1
        · subst e; simpa using ⟨pk.low',pk.high',pk.after⟩
        · simpa [e] using k1 t (by omega)
      · by_cases e : t = u
        · subst e; simpa using ⟨⟨i',g,pk⟩,c⟩
        · simpa [show t ≠ u+1 by omega,e] using k2 t (by omega)
    · exact ⟨u,by omega,k,k0,k1,k2,.inr ⟨by omega,s⟩⟩

end
end Gacs.Paper.SteadyBirth.Erosion
