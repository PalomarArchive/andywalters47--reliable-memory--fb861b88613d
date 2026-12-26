module

public import Cut22.Erosion

/-! The whole row with protected true ends. A break which exists at the end is followed back through time. The part on
each side of this moving break is a row of `Erosion`, seen from its open side. So after a fixed time a row is complete
or empty. There is no assumption on where a break is, whether it stays there, or in which direction a repair goes. -/

@[expose] public section

namespace Gacs.Paper.Contested.Erosion
open scoped Classical
noncomputable section

/-- One local event in a row of slots 0,…,Q-1. Slot 0 is protected on its left and slot Q-1 on its right. -/
inductive Event (Q : ℤ) (a b : Row) : Prop
  | idle : b.cell = a.cell → b.link = a.link → b.gave = a.gave → b.took = a.took → Event Q a b
  | mark (i z) : a.cell i = some z → b.cell = Function.update a.cell i (some ⟨z.lev,true⟩) →
      b.link = a.link → b.gave = a.gave → b.took = a.took → Event Q a b
  /-- Clearing a mark or releasing a load. Neither side is exposed, and no partner has a higher load. -/
  | clear (i z l) : a.cell i = some z → (i < Q-1 → a.link i) → (0 < i → a.link (i-1)) →
      (∀ w, a.cell (i+1) = some w → w.lev ≤ z.lev) → (∀ w, a.cell (i-1) = some w → w.lev ≤ z.lev) →
      b.cell = Function.update a.cell i (some ⟨l,false⟩) → b.link = a.link → b.gave = a.gave → b.took = a.took →
      Event Q a b
  /-- A cell with an open side dies. A donor does not give while the partner behind it is dying. So a partner of the
  dying cell which has given away from it is already marked when its child still has a higher load. -/
  | die (i) : a.cell i ≠ none → ((i < Q-1 ∧ ¬a.link i) ∨ (0 < i ∧ ¬a.link (i-1))) →
      (a.link i → a.link (i+1) → a.gave (i+1) → ∀ z w, a.cell (i+1) = some z → a.cell (i+2) = some w →
        0 < z.lev → z.lev < w.lev → z.mark = true) →
      (a.link (i-1) → a.link (i-2) → a.took (i-2) → ∀ z w, a.cell (i-1) = some z → a.cell (i-2) = some w →
        0 < z.lev → z.lev < w.lev → z.mark = true) →
      b.cell = Function.update a.cell i none → (∀ j, b.link j ↔ a.link j ∧ j ≠ i ∧ j ≠ i-1) →
      (∀ j, b.gave j ↔ a.gave j ∧ j ≠ i ∧ j ≠ i-1) → (∀ j, b.took j ↔ a.took j ∧ j ≠ i ∧ j ≠ i-1) → Event Q a b
  | give (i z) : a.cell i = some z → z.mark = false → z.lev < top → a.link (i-1) → a.cell (i+1) = none →
      b.cell = Function.update a.cell (i+1) (some ⟨z.lev+1,false⟩) → b.link i →
      (∀ j, j ≠ i → j ≠ i+1 → (b.link j ↔ a.link j)) → b.gave i → (∀ j, j ≠ i → (b.gave j ↔ a.gave j)) →
      b.took = a.took → Event Q a b
  | back (i z) : a.cell i = some z → z.mark = false → z.lev < top → a.link i → a.cell (i-1) = none →
      b.cell = Function.update a.cell (i-1) (some ⟨z.lev+1,false⟩) → b.link (i-1) →
      (∀ j, j ≠ i-1 → j ≠ i-2 → (b.link j ↔ a.link j)) → b.took (i-1) → (∀ j, j ≠ i-1 → (b.took j ↔ a.took j)) →
      b.gave = a.gave → Event Q a b
  /-- Two neighbouring cells become partners. -/
  | join (i) : a.cell i ≠ none → a.cell (i+1) ≠ none → b.cell = a.cell →
      (∀ j, b.link j ↔ a.link j ∨ j = i) → b.gave = a.gave → b.took = a.took → Event Q a b

/-- The part up to slot k. -/
def upto (a : Row) (k : ℤ) : Row := ⟨fun i => if i ≤ k then a.cell i else none,fun i => a.link i ∧ i < k,
  fun i => a.gave i ∧ i < k,a.took⟩

theorem upto_sound {Q k : ℤ} {a : Row} (h : Sound Q a) : Sound Q (upto a k) := by
  constructor
  · intro i on; exact h.low i (by simp only [upto] at on; split at on <;> simp_all)
  · intro i on; exact h.high i (by simp only [upto] at on; split at on <;> simp_all)
  · intro i l; simpa [upto,l.2.le] using h.left i l.1
  · intro i l; simpa [upto,show i+1 ≤ k by have := l.2; omega] using h.right i l.1
  · intro i z on; exact h.load i z (by simp only [upto] at on; split at on <;> simp_all)

theorem upto_update {a : Row} {k i : ℤ} {v : Option Cell} (h : i ≤ k) :
    (fun j => if j ≤ k then Function.update a.cell i v j else none) =
      Function.update (upto a k).cell i v := by
  funext j
  by_cases e : j = i
  · subst e; simp [h]
  · simp [Function.update_of_ne e,upto]

theorem upto_same {a : Row} {k i : ℤ} {v : Option Cell} (h : k < i) :
    (fun j => if j ≤ k then Function.update a.cell i v j else none) = (upto a k).cell := by
  funext j
  by_cases e : j ≤ k
  · simp [e,upto,Function.update_of_ne (show j ≠ i by omega)]
  · simp [e,upto]

/-- Follow a break one event back. The part on its left makes one event of `Erosion`. -/
theorem Event.trace {Q : ℤ} {a c : Row} (sa : Sound Q a) (st : Event Q a c) {j : ℤ} (j0 : 0 ≤ j) (jQ : j < Q-1)
    (br : ¬c.link j) : ∃ i, 0 ≤ i ∧ i < Q-1 ∧ ¬a.link i ∧ Step (upto a i) (upto c j) := by
  cases st with
  | idle e l g _ =>
    exact ⟨j,j0,jQ,by rwa [l] at br,.idle (by simp only [upto,e]) (by simp only [upto,l]) (by simp only [upto,g])⟩
  | mark i z on e l g _ =>
    refine ⟨j,j0,jQ,by rwa [l] at br,?_⟩
    by_cases h : i ≤ j
    · exact .mark i z (by simp [upto,h,on]) (by simp only [upto,e]; exact upto_update h) (by simp only [upto,l])
        (by simp only [upto,g])
    · exact .idle (by simp only [upto,e]; exact upto_same (by omega)) (by simp only [upto,l]) (by simp only [upto,g])
  | clear i z v on r _ hr _ e l g _ =>
    rw [l] at br
    refine ⟨j,j0,jQ,br,?_⟩
    by_cases h : i ≤ j
    · have lk := r (by omega)
      have ne : i ≠ j := by rintro rfl; exact br lk
      exact .clear i z v (by simp [upto,h,on]) ⟨lk,by omega⟩
        (fun w hw => hr w (by simpa [upto,show i+1 ≤ j by omega] using hw))
        (by simp only [upto,e]; exact upto_update h) (by simp only [upto,l])
        (by simp only [upto,g])
    · exact .idle (by simp only [upto,e]; exact upto_same (by omega)) (by simp only [upto,l]) (by simp only [upto,g])
  | die i on op seen _ e l g _ =>
    have i0 := sa.low i on
    have iQ := sa.high i on
    by_cases old : a.link j
    · have near : j = i ∨ j = i-1 := by by_contra q; push Not at q; exact br ((l j).mpr ⟨old,q⟩)
      rcases near with rfl|rfl
      · have q := op.resolve_left (fun q => q.2 old)
        refine ⟨j-1,by omega,by omega,q.2,.idle ?_ ?_ ?_⟩
        · funext k
          simp only [upto,e]
          by_cases kj : k = j
          · subst kj; simp
          · rw [Function.update_of_ne kj]
            by_cases h : k ≤ j
            · simp [h,show k ≤ j-1 by omega]
            · simp [h,show ¬k ≤ j-1 by omega]
        · funext k
          simp only [upto,l,eq_iff_iff]
          constructor
          · rintro ⟨⟨x,y,z⟩,w⟩; exact ⟨x,by omega⟩
          · rintro ⟨x,y⟩; exact ⟨⟨x,by omega,by omega⟩,by omega⟩
        · funext k
          simp only [upto,g,eq_iff_iff]
          constructor
          · rintro ⟨⟨x,y,z⟩,w⟩; exact ⟨x,by omega⟩
          · rintro ⟨x,y⟩; exact ⟨⟨x,by omega,by omega⟩,by omega⟩
      · have q := op.resolve_right (fun q => q.2 old)
        refine ⟨i,i0,q.1,q.2,.die i (by simpa [upto] using on) (.inl fun x => absurd x.2 (by omega))
          (fun x => absurd x.2 (by omega)) ?_ ?_ ?_⟩
        · funext k
          simp only [upto,e]
          by_cases ki : k = i
          · subst ki; simp
          · rw [Function.update_of_ne ki,Function.update_of_ne ki]
            by_cases h : k ≤ i
            · simp [h,show k ≤ i-1 by omega]
            · simp [h,show ¬k ≤ i-1 by omega]
        · intro k
          simp only [upto,l]
          constructor
          · rintro ⟨⟨x,y,z⟩,w⟩; exact ⟨⟨x,by omega⟩,y,z⟩
          · rintro ⟨⟨x,w⟩,y,z⟩; exact ⟨⟨x,y,z⟩,by omega⟩
        · intro k
          simp only [upto,g]
          constructor
          · rintro ⟨⟨x,y,z⟩,w⟩; exact ⟨⟨x,by omega⟩,y,z⟩
          · rintro ⟨⟨x,w⟩,y,z⟩; exact ⟨⟨x,y,z⟩,by omega⟩
    · refine ⟨j,j0,jQ,old,?_⟩
      by_cases h : i ≤ j
      · refine .die i (by simpa [upto,h] using on) ?_ ?_ (by simp only [upto,e]; exact upto_update h) ?_ ?_
        · rcases op with q|q
          · exact .inl fun x => q.2 x.1
          · exact .inr fun x => q.2 x.1
        · rintro ⟨x,_⟩ ⟨y,y'⟩ ⟨w,_⟩ z v hz hv
          exact seen x y w z v (by simpa [upto,show i+1 ≤ j by omega] using hz)
            (by simpa [upto,show i+2 ≤ j by omega] using hv)
        · intro k; simp only [upto,l]; tauto
        · intro k; simp only [upto,g]; tauto
      · refine .idle (by simp only [upto,e]; exact upto_same (by omega)) ?_ ?_ <;> funext k <;>
          simp only [upto,l,g,eq_iff_iff] <;> constructor
        · rintro ⟨⟨x,_,_⟩,w⟩; exact ⟨x,w⟩
        · rintro ⟨x,w⟩; exact ⟨⟨x,by omega,by omega⟩,w⟩
        · rintro ⟨⟨x,_,_⟩,w⟩; exact ⟨x,w⟩
        · rintro ⟨x,w⟩; exact ⟨⟨x,by omega,by omega⟩,w⟩
  | give i z on um lt rear free e new l gn g _ =>
    have ne : j ≠ i := by rintro rfl; exact br new
    have old : ¬a.link j := by
      by_cases h : j = i+1
      · subst h; exact fun q => sa.left _ q free
      · rwa [←l j ne h]
    refine ⟨j,j0,jQ,old,?_⟩
    by_cases h : i ≤ j
    · refine .give i z (by simp [upto,h,on]) um lt ⟨rear,by omega⟩ (by simp [upto,free])
        (by simp only [upto,e]; exact upto_update (by omega)) ⟨new,by omega⟩ ?_ ⟨gn,by omega⟩ ?_
      · intro k k1 k2; simp only [upto,l k k1 k2]
      · intro k k1; simp only [upto,g k k1]
    · refine .idle (by simp only [upto,e]; exact upto_same (by omega)) ?_ ?_ <;> funext k <;>
        simp only [upto,eq_iff_iff] <;> by_cases w : k < j
      · rw [l k (by omega) (by omega)]
      · simp [w]
      · rw [g k (by omega)]
      · simp [w]
  | back i z on um _ front free e new l _ _ g =>
    have ne : j ≠ i-1 := by rintro rfl; exact br new
    have old : ¬a.link j := by
      by_cases h : j = i-2
      · subst h; exact fun q => sa.right _ q (by rw [show i-2+1 = i-1 by ring]; exact free)
      · rwa [←l j ne h]
    refine ⟨j,j0,jQ,old,?_⟩
    have ne' : j ≠ i := by rintro rfl; exact old front
    by_cases h : i ≤ j
    · refine .back i z (by simp [upto,h,on]) um ⟨front,by omega⟩ (by simp [upto,free])
        (by simp only [upto,e]; exact upto_update (by omega)) ⟨new,by omega⟩ ?_ (by simp only [upto,g])
      intro k k1 k2; simp only [upto,l k k1 k2]
    · refine .idle (by simp only [upto,e]; exact upto_same (by omega)) ?_ (by simp only [upto,g])
      funext k
      simp only [upto,eq_iff_iff]
      by_cases w : k < j
      · rw [l k (by omega) (by omega)]
      · simp [w]
  | join i here up e l g _ =>
    have old : ¬a.link j := fun q => br ((l j).mpr (.inl q))
    have ne : j ≠ i := fun q => br ((l j).mpr (.inr q))
    refine ⟨j,j0,jQ,old,?_⟩
    by_cases h : i ≤ j
    · refine .join i (by simpa [upto,h] using here) (by simpa [upto,show i+1 ≤ j by omega] using up)
        (by simp only [upto,e]) ?_ (by simp only [upto,g])
      intro k; simp only [upto,l]
      constructor
      · rintro ⟨x|x,y⟩
        · exact .inl ⟨x,y⟩
        · exact .inr x
      · rintro (⟨x,y⟩|rfl)
        · exact ⟨.inl x,y⟩
        · exact ⟨.inr rfl,by omega⟩
    · refine .idle (by simp only [upto,e]) ?_ (by simp only [upto,g])
      funext k; simp only [upto,l,eq_iff_iff]
      constructor
      · rintro ⟨x|x,y⟩
        · exact ⟨x,y⟩
        · omega
      · rintro ⟨x,y⟩; exact ⟨.inl x,y⟩

/-- Unmarked, and open or below a higher partner on its left. -/
def WaitingLeft (a : Row) (i : ℤ) : Prop :=
  ∃ z, a.cell i = some z ∧ z.mark = false ∧ (¬a.link (i-1) ∨ ∃ w, a.cell (i-1) = some w ∧ z.lev < w.lev)
def StruckLeft (a : Row) (i : ℤ) : Prop := ∃ z, a.cell i = some z ∧ z.mark = true ∧ ¬a.link (i-1)

/-- A record of the whole row. The two timers run only at a side which is not a true end. -/
structure Whole (Q : ℤ) (M D : ℕ) (x : ℕ → Row) (T : ℕ → ℕ) (N : ℕ) : Prop where
  sound : ∀ t ≤ N, Sound Q (x t)
  event : ∀ t < N, Event Q (x t) (x (t+1))
  wait : ∀ i t u, i < Q-1 → t ≤ u → u ≤ N → (∀ w, t ≤ w → w < u → Waiting (x w) i) → T u ≤ T t+M
  fall : ∀ i t u, i < Q-1 → t ≤ u → u ≤ N → (∀ w, t ≤ w → w < u → Struck (x w) i) → T u ≤ T t+D
  waitLeft : ∀ i t u, 0 < i → t ≤ u → u ≤ N → (∀ w, t ≤ w → w < u → WaitingLeft (x w) i) → T u ≤ T t+M
  fallLeft : ∀ i t u, 0 < i → t ≤ u → u ≤ N → (∀ w, t ≤ w → w < u → StruckLeft (x w) i) → T u ≤ T t+D

theorem follow {Q : ℤ} {x : ℕ → Row} (N : ℕ) (so : ∀ t ≤ N, Sound Q (x t)) (ev : ∀ t < N, Event Q (x t) (x (t+1))) :
    ∀ j, 0 ≤ j → j < Q-1 → ¬(x N).link j → ∃ k : ℕ → ℤ, k N = j ∧
      (∀ t ≤ N, 0 ≤ k t ∧ k t < Q-1 ∧ ¬(x t).link (k t)) ∧
      ∀ t < N, Step (upto (x t) (k t)) (upto (x (t+1)) (k (t+1))) := by
  induction N with
  | zero =>
    intro j a b c
    exact ⟨fun _ => j,rfl,fun t h => by obtain rfl : t = 0 := by omega
                                        exact ⟨a,b,c⟩,fun t h => by omega⟩
  | succ N ih =>
    intro j a b c
    obtain ⟨i,i0,iQ,open',st⟩ := (ev N (by omega)).trace (so N (by omega)) a b c
    obtain ⟨k,kN,k1,k2⟩ := ih (fun t h => so t (by omega)) (fun t h => ev t (by omega)) i i0 iQ open'
    refine ⟨fun t => if t = N+1 then j else k t,by simp,fun t h => ?_,fun t h => ?_⟩
    · by_cases e : t = N+1
      · subst e; simpa using ⟨a,b,c⟩
      · simpa [e] using k1 t (by omega)
    · by_cases e : t = N
      · subst e; simpa [kN] using st
      · simpa [show t ≠ N+1 by omega,e] using k2 t (by omega)

/-- 45·Q chains, each of 44 mark times and 44 deaths. -/
def erosionTime (Q : ℤ) (M D : ℕ) : ℕ := ((top+2)*Q.toNat)*((top+1)*(M+D))

/-- Everything on the left of a late break is gone. -/
theorem Whole.left_gone {Q : ℤ} {M D N : ℕ} {x : ℕ → Row} {T : ℕ → ℕ} (R : Whole Q M D x T N) {j : ℤ}
    (j0 : 0 ≤ j) (jQ : j < Q-1) (br : ¬(x N).link j) (late : T 0+erosionTime Q M D < T N) :
    ∀ i ≤ j, (x N).cell i = none := by
  obtain ⟨k,kN,k1,k2⟩ := follow N R.sound R.event j j0 jQ br
  have run : Run Q M D (fun t => upto (x t) (k t)) T N := by
    have inside {w i} (h : (upto (x w) (k w)).cell i ≠ none) : i ≤ k w := by
      by_contra q; exact h (by simp [upto,q])
    have bare {w i} (wN : w ≤ N) (h : ¬(upto (x w) (k w)).link i) (ik : i ≤ k w) : ¬(x w).link i := by
      intro q
      rcases ik.lt_or_eq with g|g
      · exact h ⟨q,g⟩
      · exact (k1 w wN).2.2 (g ▸ q)
    constructor
    · exact fun t h => upto_sound (R.sound t h)
    · exact k2
    · intro i t u tu uN h
      rcases tu.lt_or_eq with l|l
      · refine R.wait i t u ?_ tu uN fun w a b => ?_
        · obtain ⟨z,hz,_⟩ := h t le_rfl l
          have := inside (by rw [hz]; simp); have := (k1 t (by omega)).2.1; omega
        · obtain ⟨z,hz,um,h⟩ := h w a b
          have ik := inside (by rw [hz]; simp)
          refine ⟨z,by simpa [upto,ik] using hz,um,h.imp (fun h => bare (by omega) h ik) ?_⟩
          rintro ⟨v,hv,lt⟩
          have := inside (by rw [hv]; simp)
          exact ⟨v,by simpa [upto,this] using hv,lt⟩
      · subst l; omega
    · intro i t u tu uN h
      rcases tu.lt_or_eq with l|l
      · refine R.fall i t u ?_ tu uN fun w a b => ?_
        · obtain ⟨z,hz,_⟩ := h t le_rfl l
          have := inside (by rw [hz]; simp); have := (k1 t (by omega)).2.1; omega
        · obtain ⟨z,hz,um,h⟩ := h w a b
          have ik := inside (by rw [hz]; simp)
          exact ⟨z,by simpa [upto,ik] using hz,um,bare (by omega) h ik⟩
      · subst l; omega
  intro i ij
  by_contra on
  have few : pieces (upto (x 0) (k 0)) Q ≤ Q.toNat := by
    have := Finset.card_filter_le (Finset.Ico 0 Q)
      (fun i => (upto (x 0) (k 0)).cell i ≠ none ∧ ¬(upto (x 0) (k 0)).link (i-1))
    simpa [pieces,starts] using this
  have b := run.eroded ⟨i,by simpa [upto,kN,ij] using on⟩
  have : ((top+1)*pieces (upto (x 0) (k 0)) Q+Q.toNat)*((top+1)*(M+D)) ≤ erosionTime Q M D := by
    unfold erosionTime
    apply Nat.mul_le_mul_right
    nlinarith
  exact absurd (b.trans (Nat.add_le_add_left this _)) (not_le.mpr late)

/-- The same row read from the right. -/
def flip (Q : ℤ) (a : Row) : Row := 
  ⟨fun i => a.cell (Q-1-i),fun i => a.link (Q-2-i),fun i => a.took (Q-2-i),fun i => a.gave (Q-2-i)⟩

theorem flip_update {Q : ℤ} {a b : Row} {i : ℤ} {v : Option Cell} (e : b.cell = Function.update a.cell i v) :
    (flip Q b).cell = Function.update (flip Q a).cell (Q-1-i) v := by
  funext j
  by_cases h : j = Q-1-i
  · subst h; simp [flip,e]
  · rw [Function.update_of_ne h]
    simp only [flip,e]
    rw [Function.update_of_ne (by omega)]

theorem flip_sound {Q : ℤ} {a : Row} (h : Sound Q a) : Sound Q (flip Q a) where
  low i on := by have := h.high _ on; omega
  high i on := by have := h.low _ on; omega
  left i l := by have := h.right _ l; rwa [show Q-2-i+1 = Q-1-i by ring] at this
  right i l := by have := h.left _ l; simpa only [flip,show Q-1-(i+1) = Q-2-i by ring] using this
  load i z on := h.load _ z on

theorem flip_event {Q : ℤ} {a b : Row} (h : Event Q a b) : Event Q (flip Q a) (flip Q b) := by
  have back1 (i : ℤ) : Q-1-(Q-1-i) = i := by ring
  have lk0 (i : ℤ) : Q-2-(Q-1-i) = i-1 := by ring
  have lk1 (i : ℤ) : Q-2-(Q-1-i-1) = i := by ring
  have c0 (i : ℤ) : Q-1-(Q-1-i+1) = i-1 := by ring
  have c1 (i : ℤ) : Q-1-(Q-1-i-1) = i+1 := by ring
  have lk2 (i : ℤ) : Q-2-(Q-1-i+1) = i-2 := by ring
  have c2 (i : ℤ) : Q-1-(Q-1-i+2) = i-2 := by ring
  have c3 (i : ℤ) : Q-1-(Q-1-i-2) = i+2 := by ring
  have lk3 (i : ℤ) : Q-2-(Q-1-i-2) = i+1 := by ring
  cases h with
  | idle e l g k => exact .idle (by simp only [flip,e]) (by simp only [flip,l]) (by simp only [flip,k]) (by simp only [flip,g])
  | mark i z on e l g k =>
    exact .mark (Q-1-i) z (by simpa only [flip,back1] using on) (flip_update e) (by simp only [flip,l])
      (by simp only [flip,k]) (by simp only [flip,g])
  | clear i z v on r l' hr hl e l g k =>
    refine .clear (Q-1-i) z v (by simpa only [flip,back1] using on) ?_ ?_ ?_ ?_ (flip_update e) (by simp only [flip,l])
      (by simp only [flip,k]) (by simp only [flip,g])
    · intro h; simpa only [flip,lk0] using l' (by omega)
    · intro h; simpa only [flip,lk1] using r (by omega)
    · simpa only [flip,c0] using hl
    · simpa only [flip,c1] using hr
  | die i on op s1 s2 e l g k =>
    refine .die (Q-1-i) (by simpa only [flip,back1] using on) ?_ ?_ ?_ (flip_update e) ?_ ?_ ?_
    · rcases op with q|q
      · exact .inr ⟨by omega,by simpa only [flip,lk1] using q.2⟩
      · exact .inl ⟨by omega,by simpa only [flip,lk0] using q.2⟩
    · simpa only [flip,lk0,lk2,c0,c2] using s2
    · simpa only [flip,lk1,lk3,c1,c3] using s1
    · intro j; simp only [flip,l]
      constructor <;> rintro ⟨x,y,z⟩ <;> exact ⟨x,by omega,by omega⟩
    · intro j; simp only [flip,k]
      constructor <;> rintro ⟨x,y,z⟩ <;> exact ⟨x,by omega,by omega⟩
    · intro j; simp only [flip,g]
      constructor <;> rintro ⟨x,y,z⟩ <;> exact ⟨x,by omega,by omega⟩
  | give i z on um lt rear free e new l gn g k =>
    refine .back (Q-1-i) z (by simpa only [flip,back1] using on) um lt (by simpa only [flip,lk0] using rear)
      (by simpa only [flip,c1] using free) ?_ (by simpa only [flip,lk1] using new) ?_
      (by simpa only [flip,lk1] using gn) ?_ (by simp only [flip,k])
    · have := flip_update (Q := Q) e; rwa [show Q-1-(i+1) = Q-1-i-1 by ring] at this
    · intro j j1 j2; exact l _ (by omega) (by omega)
    · intro j j1; exact g _ (by omega)
  | back i z on um lt rear free e new l gn g k =>
    refine .give (Q-1-i) z (by simpa only [flip,back1] using on) um lt (by simpa only [flip,lk1] using rear)
      (by simpa only [flip,c0] using free) ?_ (by simpa only [flip,lk0] using new) ?_
      (by simpa only [flip,lk0] using gn) ?_ (by simp only [flip,k])
    · have := flip_update (Q := Q) e; rwa [show Q-1-(i-1) = Q-1-i+1 by ring] at this
    · intro j j1 j2; exact l _ (by omega) (by omega)
    · intro j j1; exact g _ (by omega)
  | join i here up e l g k =>
    refine .join (Q-2-i) ?_ ?_ (by simp only [flip,e]) ?_ (by simp only [flip,k]) (by simp only [flip,g])
    · simpa only [flip,show Q-1-(Q-2-i) = i+1 by ring] using up
    · simpa only [flip,show Q-1-(Q-2-i+1) = i by ring] using here
    · intro j; simp only [flip,l]
      constructor <;> rintro (x|x) <;> first | exact .inl x | exact .inr (by omega)

theorem Whole.flip {Q : ℤ} {M D N : ℕ} {x : ℕ → Row} {T : ℕ → ℕ} (R : Whole Q M D x T N) :
    Whole Q M D (fun t => flip Q (x t)) T N where
  sound t h := flip_sound (R.sound t h)
  event t h := flip_event (R.event t h)
  wait i t u iQ a b h := R.waitLeft (Q-1-i) t u (by omega) a b fun w p q => by
    obtain ⟨z,hz,um,k⟩ := h w p q
    exact ⟨z,hz,um,by simpa only [Erosion.flip,show Q-1-i-1 = Q-2-i by ring,show Q-1-(i+1) = Q-2-i by ring] using k⟩
  fall i t u iQ a b h := R.fallLeft (Q-1-i) t u (by omega) a b fun w p q => by
    obtain ⟨z,hz,um,k⟩ := h w p q
    exact ⟨z,hz,um,by simpa only [Erosion.flip,show Q-1-i-1 = Q-2-i by ring] using k⟩
  waitLeft i t u i0 a b h := R.wait (Q-1-i) t u (by omega) a b fun w p q => by
    obtain ⟨z,hz,um,k⟩ := h w p q
    exact ⟨z,hz,um,by simpa only [Erosion.flip,show Q-2-(i-1) = Q-1-i by ring,show Q-1-(i-1) = Q-1-i+1 by ring] using k⟩
  fallLeft i t u i0 a b h := R.fall (Q-1-i) t u (by omega) a b fun w p q => by
    obtain ⟨z,hz,um,k⟩ := h w p q
    exact ⟨z,hz,um,by simpa only [Erosion.flip,show Q-2-(i-1) = Q-1-i by ring] using k⟩

/-- **After the erosion time a row is complete or empty.** -/
theorem Whole.complete_or_empty {Q : ℤ} {M D N : ℕ} {x : ℕ → Row} {T : ℕ → ℕ} (R : Whole Q M D x T N)
    (late : T 0+erosionTime Q M D < T N) :
    (∀ j, 0 ≤ j → j < Q-1 → (x N).link j) ∨ ∀ i, (x N).cell i = none := by
  by_cases h : ∀ j, 0 ≤ j → j < Q-1 → (x N).link j
  · exact .inl h
  push Not at h
  obtain ⟨j,j0,jQ,br⟩ := h
  refine .inr fun i => ?_
  rcases le_or_gt i j with ij|ij
  · exact R.left_gone j0 jQ br late i ij
  · have := R.flip.left_gone (j := Q-2-j) (by omega) (by omega)
      (by simpa only [Erosion.flip,show Q-2-(Q-2-j) = j by ring] using br) late (Q-1-i) (by omega)
    simpa only [Erosion.flip,show Q-1-(Q-1-i) = i by ring] using this

/-- The laws are not contradictory, and the first alternative is real. A complete quiet row obeys them for ever. -/
def healthy (Q : ℤ) : Row :=
  ⟨fun i => if 0 ≤ i ∧ i < Q then some ⟨0,false⟩ else none,fun i => 0 ≤ i ∧ i < Q-1,fun _ => False,fun _ => False⟩

theorem healthy_whole (Q : ℤ) (M D N : ℕ) (T : ℕ → ℕ) : Whole Q M D (fun _ => healthy Q) T N := by
  have lev {i z} (h : (healthy Q).cell i = some z) : z = ⟨0,false⟩ ∧ 0 ≤ i ∧ i < Q := by
    simp only [healthy] at h
    split at h
    · rename_i k; exact ⟨(Option.some.inj h).symm,k⟩
    · cases h
  have triv {t u : ℕ} {p : Prop} {c : ℕ} (tu : t ≤ u) (h : ∀ w, t ≤ w → w < u → p) (n : ¬p) : T u ≤ T t+c := by
    rcases tu.lt_or_eq with l|l
    · exact absurd (h t le_rfl l) n
    · subst l; omega
  constructor
  · intro t _
    constructor
    · intro i on; obtain ⟨z,h⟩ := Option.ne_none_iff_exists'.mp on; exact (lev h).2.1
    · intro i on; obtain ⟨z,h⟩ := Option.ne_none_iff_exists'.mp on; exact (lev h).2.2
    · rintro i ⟨a,b⟩; simp [healthy,a,show i < Q by omega]
    · rintro i ⟨a,b⟩; simp [healthy,show 0 ≤ i+1 by omega,show i+1 < Q by omega]
    · intro i z h; simp [(lev h).1]
  · exact fun _ _ => .idle rfl rfl rfl rfl
  · intro i t u iQ tu _ h
    refine triv tu h ?_
    rintro ⟨z,hz,_,q|⟨w,hw,q⟩⟩
    · exact q ⟨(lev hz).2.1,iQ⟩
    · rw [(lev hz).1,(lev hw).1] at q; simp at q
  · intro i t u iQ tu _ h
    refine triv tu h ?_
    rintro ⟨z,hz,q,_⟩; rw [(lev hz).1] at q; cases q
  · intro i t u i0 tu _ h
    refine triv tu h ?_
    rintro ⟨z,hz,_,q|⟨w,hw,q⟩⟩
    · exact q ⟨by omega,by have := (lev hz).2.2; omega⟩
    · rw [(lev hz).1,(lev hw).1] at q; simp at q
  · intro i t u i0 tu _ h
    refine triv tu h ?_
    rintro ⟨z,hz,q,_⟩; rw [(lev hz).1] at q; cases q

/-- With the lab's calls (mark 3,200,000, death 5,682) the time is below 6.4·10⁹ per slot. -/
theorem erosion_small (Q : ℤ) : erosionTime Q 3200006 5682 ≤ 6400000000*Q.toNat := by
  unfold erosionTime top
  omega

end
end Gacs.Paper.Contested.Erosion
