module

public import Gacs.Paper.Frontier.HueTrace

/-! §21.12. The front between two colors as a discrete sequence of sets of cells. The pair at the front is followed back in time. It rises only
when its right cell is lost, and then by a constant number of widths. A cell beyond the pair came from beyond the pair. -/

@[expose] public section

namespace Gacs.Paper.Frontier.HueFilm
open scoped Classical

/-- The cells of the two colors at the dates 0 to n. In the window every new cell has a parent of its color, which stands before and after. -/
structure Films (B : ℤ) (n : ℕ) where
  bad : ℕ → ℤ → Prop
  good : ℕ → ℤ → Prop
  lo : ℤ
  hi : ℤ
  pos : 0 < B
  legal : ∀ i ≤ n, ∀ x y, (bad i x ∨ good i x) → (bad i y ∨ good i y) → x < y → x+B ≤ y
  one : ∀ i ≤ n, ∀ x, bad i x → ¬good i x
  badBorn : ∀ i < n, ∀ x, lo ≤ x → x ≤ hi → bad (i+1) x → bad i x ∨
    ∃ y, (y = x-B ∨ y = x+B) ∧ bad i y ∧ bad (i+1) y
  goodBorn : ∀ i < n, ∀ x, lo ≤ x → x ≤ hi → good (i+1) x → good i x ∨
    ∃ y, (y = x-B ∨ y = x+B) ∧ good i y ∧ good (i+1) y

variable {B : ℤ} {n i : ℕ} (F : Films B n)

/-- A bad cell q and a good cell c with nothing between. -/
structure Films.Pair (i : ℕ) (q c : ℤ) : Prop where
  bad : F.bad i q
  good : F.good i c
  lt : q < c
  clear : ∀ x, q < x → x < c → ¬F.bad i x ∧ ¬F.good i x

/-- The pair (q,c) at i goes over into the pair (q₁,c₁) at i+1. -/
structure Films.Link (i : ℕ) (q c q₁ c₁ : ℤ) : Prop where
  stay : F.good (i+1) c → c = c₁ ∨ c = c₁+B ∧ ¬F.good i c₁
  lost : ¬F.good (i+1) c → q₁ ≤ c ∧ c < c₁
  order : ∀ z, F.good i z → q₁ ≤ z → c ≤ z
  low : q₁-B ≤ q
  top : c ≤ c₁+B

variable {F}

/-- Between a bad cell and a good cell to its right there is a pair, and its good cell is the first one. -/
theorem Films.first (le : i ≤ n) {p c : ℤ} (hp : F.bad i p) (hc : F.good i c) (lt : p < c) :
    ∃ q' c', p ≤ q' ∧ c' ≤ c ∧ F.Pair i q' c' ∧ ∀ x, p ≤ x → F.good i x → c' ≤ x := by
  let S := (Finset.Icc p c).filter fun x => F.good i x
  have ne : S.Nonempty := ⟨c,by simp [S,lt.le,hc]⟩
  let c' := S.min' ne
  have cm : c' ∈ S := S.min'_mem ne
  have cg : p ≤ c' ∧ c' ≤ c ∧ F.good i c' := by simpa [S,and_assoc] using cm
  have least (x : ℤ) (px : p ≤ x) (gx : F.good i x) : c' ≤ x := by
    by_cases xc : x ≤ c
    · exact S.min'_le x (by simp [S,px,xc,gx])
    omega
  let U := (Finset.Ico p c').filter fun x => F.bad i x
  have pc : p < c' := cg.1.lt_of_ne fun e => F.one i le p hp (e ▸ cg.2.2)
  have ne' : U.Nonempty := ⟨p,by simp [U,pc,hp]⟩
  let q' := U.max' ne'
  have qm : q' ∈ U := U.max'_mem ne'
  have qg : (p ≤ q' ∧ q' < c') ∧ F.bad i q' := by simpa [U] using qm
  refine ⟨q',c',qg.1.1,cg.2.1,⟨qg.2,cg.2.2,qg.1.2,fun x l r => ⟨fun b => ?_,fun g => ?_⟩⟩,least⟩
  · have := U.le_max' x (by simp [U,b,r,(qg.1.1.trans l.le)])
    exact (this.trans_lt l).false
  have := least x (qg.1.1.trans l.le) g
  omega

/-- One step back. -/
theorem Films.back (le : i < n) {q c : ℤ} (P : F.Pair (i+1) q c) (lo : F.lo ≤ q) (hi : c ≤ F.hi) :
    ∃ q' c', F.Pair i q' c' ∧ F.Link i q' c' q c := by
  have pos := F.pos
  have wide := F.legal (i+1) le q c (.inl P.bad) (.inr P.good) P.lt
  have lt := P.lt
  obtain ⟨p,hp,pq⟩ : ∃ p, F.bad i p ∧ (p = q ∨ p = q-B) := by
    rcases F.badBorn i le q lo (by omega) P.bad with h|⟨y,e|e,old,now⟩
    · exact ⟨q,h,.inl rfl⟩
    · exact ⟨y,old,.inr e⟩
    rcases wide.lt_or_eq with l|l
    · exact absurd now (P.clear y (by omega) (by omega)).1
    exact absurd P.good (F.one _ le _ (by rwa [e,l] at now))
  obtain ⟨d,hd,dc,dn⟩ : ∃ d, F.good i d ∧ (d = c ∨ d = c+B ∧ ¬F.good i c) ∧ F.good (i+1) d := by
    by_cases old : F.good i c
    · exact ⟨c,old,.inl rfl,P.good⟩
    rcases F.goodBorn i le c (by omega) hi P.good with h|⟨y,e|e,old',now⟩
    · exact absurd h old
    · rcases wide.lt_or_eq with l|l
      · exact absurd now (P.clear y (by omega) (by omega)).2
      exact absurd now (F.one _ le _ (by rw [e,show c-B = q by omega]; exact P.bad))
    exact ⟨y,old',.inr ⟨e,old⟩,now⟩
  obtain ⟨q',c',pq',cd,P',least⟩ := Films.first (F:=F) le.le hp hd (by omega)
  have pc : p+B ≤ c' := F.legal i le.le p c' (.inl hp) (.inr P'.good) (pq'.trans_lt P'.lt)
  refine ⟨q',c',P',⟨fun g => ?_,fun g => ⟨by omega,?_⟩,fun z gz qz => least z (by omega) gz,by omega,by omega⟩⟩
  · have ne : c' ≠ q := fun e => F.one _ le _ P.bad (e ▸ g)
    have ge : c ≤ c' := by
      by_contra no
      exact (P.clear c' (by omega) (by omega)).2 g
    rcases dc with e|⟨e,no⟩
    · left; omega
    right
    refine ⟨?_,no⟩
    rcases ge.lt_or_eq with l|l
    · have := F.legal (i+1) le c c' (.inr P.good) (.inr g) l
      omega
    exact absurd (l ▸ P'.good) no
  have ne : c' ≠ d := fun e => g (e ▸ dn)
  have ne' : c' ≠ c := fun e => g (e ▸ P.good)
  rcases dc with e|⟨e,_⟩
  · omega
  have := F.legal i le.le c' d (.inr P'.good) (.inr hd) (by omega)
  omega

/-- The pairs from the date at which the bad color stands left of a. -/
structure Films.Front (F : Films B n) (m k : ℕ) (a e : ℤ) (q c : ℕ → ℤ) : Prop where
  le : m ≤ k
  start : q m < a
  floor : ∀ i, m < i → i ≤ k → a ≤ q i
  pair : ∀ i, m ≤ i → i ≤ k → F.Pair i (q i) (c i)
  link : ∀ i, m ≤ i → i < k → F.Link i (q i) (c i) (q (i+1)) (c (i+1))
  gap : ∀ i, m < i → i ≤ k → c i < q i+6*B
  cap : ∀ i, m ≤ i → i ≤ k → c i < e+8*B

/-- Follow the last pair back until the bad color stands left of a. -/
theorem Films.front {a e : ℤ} (ae : a ≤ e) (lo : F.lo ≤ a) (hi : e+8*B ≤ F.hi) (none : ∀ x, a ≤ x → x < e+8*B → ¬F.bad 0 x)
    (gap : ∀ i ≤ n, ∀ q c, a ≤ q → q < e+B → F.Pair i q c → c < q+6*B)
    (mid : ∀ i < n, ∀ x, a ≤ x → x < e+8*B → F.bad i x → x < e) (k : ℕ) :
    ∀ q₀ c₀, k ≤ n → F.Pair k q₀ c₀ → q₀ < e+B → c₀ < e+8*B →
      ∃ m q c, F.Front m k a e q c ∧ q k = q₀ ∧ c k = c₀ := by
  have pos := F.pos
  have base (k : ℕ) (q₀ c₀ : ℤ) (P : F.Pair k q₀ c₀) (cap : c₀ < e+8*B) (out : q₀ < a) :
      ∃ m q c, F.Front m k a e q c ∧ q k = q₀ ∧ c k = c₀ :=
    ⟨k,fun _ => q₀,fun _ => c₀,⟨le_rfl,out,fun i a b => by omega,
      fun i a b => by obtain rfl : i = k := le_antisymm b a; exact P,
      fun i a b => by omega,fun i a b => by omega,fun _ _ _ => cap⟩,rfl,rfl⟩
  induction k with
  | zero =>
    intro q₀ c₀ _ P qe ce
    by_cases out : q₀ < a
    · exact base 0 q₀ c₀ P ce out
    exact absurd P.bad (none q₀ (not_lt.mp out) (by omega))
  | succ k ih =>
    intro q₀ c₀ kn P qe ce
    by_cases out : q₀ < a
    · exact base _ q₀ c₀ P ce out
    have g := gap (k+1) kn q₀ c₀ (not_lt.mp out) qe P
    obtain ⟨q',c',P',L⟩ := Films.back (F:=F) (i:=k) kn P (by omega) (by omega)
    have t := L.top
    have l := P'.lt
    have qe' : q' < e := by
      by_cases low : q' < a
      · omega
      exact mid k kn q' (not_lt.mp low) (by omega) P'.bad
    have ce' : c' < e+8*B := by
      by_cases low : a ≤ q'
      · have := gap k (by omega) q' c' low (by omega) P'
        omega
      omega
    obtain ⟨m,q,c,X,eq,ec⟩ := ih q' c' (by omega) P' (by omega) ce'
    have mk := X.le
    refine ⟨m,Function.update q (k+1) q₀,Function.update c (k+1) c₀,⟨by omega,?_,?_,?_,?_,?_,?_⟩,by simp,by simp⟩
    · rw [Function.update_of_ne (by omega)]; exact X.start
    · intro i mi ik
      rcases eq_or_ne i (k+1) with r|r
      · subst r; simpa using out
      rw [Function.update_of_ne r]; exact X.floor i mi (by omega)
    · intro i mi ik
      rcases eq_or_ne i (k+1) with r|r
      · subst r; simpa using P
      rw [Function.update_of_ne r,Function.update_of_ne r]; exact X.pair i mi (by omega)
    · intro i mi ik
      rw [Function.update_of_ne (by omega : i ≠ k+1),Function.update_of_ne (by omega : i ≠ k+1)]
      rcases eq_or_ne i k with r|r
      · subst r; simpa [eq,ec] using L
      rw [Function.update_of_ne (by omega : i+1 ≠ k+1),Function.update_of_ne (by omega : i+1 ≠ k+1)]
      exact X.link i mi (by omega)
    · intro i mi ik
      rcases eq_or_ne i (k+1) with r|r
      · subst r; simpa using g
      rw [Function.update_of_ne r,Function.update_of_ne r]; exact X.gap i mi (by omega)
    intro i mi ik
    rcases eq_or_ne i (k+1) with r|r
    · subst r; simpa using ce
    rw [Function.update_of_ne r]; exact X.cap i mi (by omega)

/-- The losses of the front cell from m up to k. -/
noncomputable def losses (F : Films B n) (c : ℕ → ℤ) (m k : ℕ) : ℕ := ((Finset.Ico m k).filter fun i => ¬F.good (i+1) (c i)).card

theorem losses_succ {c : ℕ → ℤ} {m k : ℕ} (mk : m ≤ k) :
    losses F c m (k+1) = losses F c m k + if F.good (k+1) (c k) then 0 else 1 := by
  unfold losses
  rw [show Finset.Ico m (k+1) = insert k (Finset.Ico m k) by ext x; simp only [Finset.mem_Ico,Finset.mem_insert]; omega,
    Finset.filter_insert]
  by_cases h : F.good (k+1) (c k)
  · simp [h]
  simp [h]

/-- The front rises only at a loss, by less than six widths. -/
theorem Films.Front.rise {m k : ℕ} {a e : ℤ} {q c : ℕ → ℤ} (X : F.Front m k a e q c) :
    ∀ i, m ≤ i → i ≤ k → c i ≤ c m+6*B*(losses F c m i:ℤ) := by
  have pos := F.pos
  intro i mi
  induction i, mi using Nat.le_induction with
  | base => intro _; simp [losses]
  | succ i mi ih =>
    intro ik
    have h := ih (by omega)
    have L := X.link i mi (by omega)
    rw [losses_succ mi]
    by_cases g : F.good (i+1) (c i)
    · rcases L.stay g with s|s <;> simp only [g,ite_true] <;> push_cast <;> nlinarith
    have s := L.lost g
    have t := X.gap (i+1) (by omega) ik
    simp only [g,ite_false]
    push_cast
    nlinarith

/-- Count of the losses. A body touches the front in one phase only, and of two phases in a row, the first one left out, one is touched. -/
theorem few {β : Type} [Fintype β] {m k : ℕ} {c : ℕ → ℤ} (hit : ℕ → β → Prop)
    (off : ∀ i, m ≤ i → i < k → ¬F.good (i+1) (c i) → ¬B ∣ c (i+1)-c i)
    (single : ∀ e i l, m ≤ i → i ≤ l → l ≤ k → hit i e → hit l e → ∀ r, i ≤ r → r ≤ l → B ∣ c r-c i)
    (near : ∀ i, m ≤ i → i < k → ¬F.good (i+1) (c i) → 0 < losses F c m i →
      ∃ l e, m ≤ l ∧ l ≤ k ∧ hit l e ∧ (losses F c m l = losses F c m i ∨ losses F c m l = losses F c m i+1)) :
    losses F c m k ≤ 2*Fintype.card β+1 := by
  have mono {i l : ℕ} (il : i ≤ l) : losses F c m i ≤ losses F c m l :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico le_rfl il))
  -- a phase between two touches of a body has no loss
  have same (e : β) (i l : ℕ) (mi : m ≤ i) (il : i ≤ l) (lk : l ≤ k) (hi : hit i e) (hl : hit l e) :
      losses F c m i = losses F c m l := by
    have grid := single e i l mi il lk hi hl
    induction l, il using Nat.le_induction with
    | base => rfl
    | succ l il ih =>
      clear ih
      have all (r : ℕ) (ir : i ≤ r) : r ≤ l+1 → losses F c m i = losses F c m r := by
        induction r, ir using Nat.le_induction with
        | base => intro _; rfl
        | succ r ir ih =>
          intro rl
          rw [losses_succ (mi.trans ir),←ih (by omega)]
          by_cases g : F.good (r+1) (c r)
          · simp [g]
          refine absurd ?_ (off r (by omega) (by omega) g)
          have a := grid r ir (by omega)
          have b := grid (r+1) (by omega) rl
          have := dvd_sub b a
          rwa [show c (r+1)-c i-(c r-c i) = c (r+1)-c r by ring] at this
      exact all (l+1) (by omega) le_rfl
  let f : β → ℕ := fun e => if h : ∃ l, m ≤ l ∧ l ≤ k ∧ hit l e then losses F c m h.choose else 0
  have value (e : β) (l : ℕ) (ml : m ≤ l) (lk : l ≤ k) (h : hit l e) : f e = losses F c m l := by
    have ex : ∃ l, m ≤ l ∧ l ≤ k ∧ hit l e := ⟨l,ml,lk,h⟩
    simp only [f,dite_eq_left ex]
    obtain ⟨a,b,d⟩ := ex.choose_spec
    rcases le_total ex.choose l with r|r
    · exact same e _ _ a r lk d h
    exact (same e _ _ ml r b h d).symm
  -- every number below the total is the number of a phase which ends with a loss
  have reach (r : ℕ) : ∀ k', m ≤ k' → k' ≤ k → r < losses F c m k' →
      ∃ i, m ≤ i ∧ i < k ∧ ¬F.good (i+1) (c i) ∧ losses F c m i = r := by
    intro k' mk'
    induction k', mk' using Nat.le_induction with
    | base => intro _ h; simp [losses] at h
    | succ k' mk' ih =>
      intro le lt
      rw [losses_succ mk'] at lt
      by_cases l : r < losses F c m k'
      · exact ih (by omega) l
      by_cases g : F.good (k'+1) (c k')
      · simp only [g,ite_true] at lt; omega
      simp only [g,ite_false] at lt
      exact ⟨k',mk',by omega,g,by omega⟩
  by_cases mk : m ≤ k
  swap
  · have : losses F c m k = 0 := by simp [losses,Finset.Ico_eq_empty_of_le (not_le.mp mk).le]
    omega
  have sub : Finset.Ico 1 (losses F c m k) ⊆
      (Finset.univ.image f) ∪ (Finset.univ.image fun e => f e-1) := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    obtain ⟨i,mi,ik,g,eq⟩ := reach r k mk le_rfl hr.2
    obtain ⟨l,e,ml,lk,h,o⟩ := near i mi ik g (by omega)
    have v := value e l ml lk h
    rw [Finset.mem_union,Finset.mem_image,Finset.mem_image]
    rcases o with o|o
    · exact .inl ⟨e,Finset.mem_univ _,by omega⟩
    exact .inr ⟨e,Finset.mem_univ _,by omega⟩
  have card := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have x : (Finset.univ.image f).card ≤ Fintype.card β := Finset.card_image_le
  have y : (Finset.univ.image fun e => f e-1).card ≤ Fintype.card β := Finset.card_image_le
  rw [Nat.card_Ico] at card
  omega

#print axioms Films.front
#print axioms Films.Front.rise
#print axioms few
end Gacs.Paper.Frontier.HueFilm
