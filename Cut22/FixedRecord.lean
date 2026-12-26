module

public import Cut22.Record

/-! FRESH, 22 Dec. Sharpening of CLAUDE_2's one-sided erosion estimate.
 The portion after the credit lemmas is a substitution into Erosion, Duel, Recede and #5734.
 Every component of at least two pitches costs two slots. A singleton at h-1 gets the extra
 slot h since the neighbor on the far side of h could permit it to make a grant. -/

@[expose] public section

namespace Gacs.Paper.Contested.Erosion
open scoped Classical
noncomputable section

def charge (a : Row) (h : ℤ) : Finset ℤ :=
  starts a h ∪ ((starts a h).filter fun i => a.link i ∨ i+1=h).image (·+1)
def units (a : Row) (h : ℤ) := (charge a h).card / 2
def Price (a : Row) (h i j : ℤ) : Prop := i ∈ starts a h ∧ (j=i ∨ (j=i+1 ∧ (a.link i ∨ i+1=h)))
theorem ticket {a : Row} {h j : ℤ} : j ∈ charge a h ↔ ∃ i, Price a h i j := by
  simp only [charge,Finset.mem_union,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro (v|⟨i,⟨v,g⟩,e⟩)
    · exact ⟨_,v,.inl rfl⟩
    · exact ⟨_,v,.inr ⟨e.symm,g⟩⟩
  · rintro ⟨i,v,rfl|⟨rfl,g⟩⟩
    · exact .inl v
    exact .inr ⟨_,⟨v,g⟩,rfl⟩
theorem subunit {a b : Row} {h k : ℤ} (s : ∀ i j, Price b k i j → j ∈ charge a h) :
    units b k ≤ units a h := by
  apply Nat.div_le_div_right
  apply Finset.card_le_card
  intro j m
  obtain ⟨i,z⟩ := ticket.mp m
  exact s i j z
theorem transplant {a b : Row} {h : ℤ} (p q : ℤ) (old : q ∈ charge a h)
    (s : ∀ i j, Price b h i j → j = p ∨ j ∈ charge a h) (off : q ∉ charge b h) :
    units b h ≤ units a h := by
  have sub : charge b h ⊆ insert p ((charge a h).erase q) := by
    intro j m
    obtain ⟨i,z⟩ := ticket.mp m
    rcases s i j z with rfl|k
    · exact Finset.mem_insert_self _ _
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun e => off (e ▸ m),k⟩)
  have c := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  have d := Finset.card_erase_add_one old
  unfold units; omega
theorem units_le {a : Row} {h : ℤ} : units a h ≤ (h.toNat+1)/2 := by
  have sub : charge a h ⊆ Finset.Icc 0 h := by
    intro j k
    obtain ⟨i,g,way⟩ := ticket.mp k
    have p := (mem_starts.mp g).1
    rw [Finset.mem_Icc]
    rcases way with rfl|⟨rfl,_⟩ <;> omega
  have z := Finset.card_le_card sub
  rw [Int.card_Icc] at z
  unfold units; omega

theorem keep_price {a b : Row} {h i j : ℤ} (p : Price b h i j) (v : a.cell i ≠ none)
    (back : ¬a.link (i-1)) (front : b.link i → a.link i) : j ∈ charge a h :=
  ticket.mpr ⟨_,mem_starts.mpr ⟨(mem_starts.mp p.1).1,v,back⟩,
    p.2.imp_right fun k => ⟨k.1,k.2.imp_left front⟩⟩
theorem reset_unit {a b : Row} (h : ℤ) (v : ∀ j, b.cell j ≠ none → a.cell j ≠ none)
    (l : b.link = a.link) : units b h ≤ units a h := by
  refine subunit fun i j p => keep_price p (v _ (mem_starts.mp p.1).2.1) ?_ (by rw [l]; exact id)
  rw [←l]
  exact (mem_starts.mp p.1).2.2

theorem units_next {Q : ℤ} {a b : Row} (sa : Sound Q a) (st : Step a b) (h : ℤ)
    (cut : ∀ z, a.cell h = some z → z.mark = false → a.link h → a.cell (h-1) = none → False) :
    units b h ≤ units a h := by
  cases st with
  | idle c l _ => exact reset_unit h (by rw [c]; exact fun _ => id) l
  | mark i z on c l _ =>
    refine reset_unit h ?_ l
    intro j v
    by_cases eq : j=i
    · simp [eq,on]
    simpa [c,eq] using v
  | clear i z _ on _ _ c l _ =>
    refine reset_unit h ?_ l
    intro j v
    by_cases eq : j=i
    · simp [eq,on]
    simpa [c,eq] using v
  | die i on op _ c l _ =>
    have off (small : i < h) : i ∉ charge b h := by
      intro t
      obtain ⟨k,g,rfl|⟨e,g'⟩⟩ := ticket.mp t
      · exact (mem_starts.mp g).2.1 (by simp [c])
      have := (mem_starts.mp g).1
      rcases g' with g'|g'
      · exact ((l k).mp g').2.2 (by omega)
      omega
    have good (k j : ℤ) (p : Price b h k j) (safe : ¬(k=i+1 ∧ a.link i)) : j ∈ charge a h := by
      obtain ⟨g,v,w⟩ := mem_starts.mp p.1
      have ne : k ≠ i := by rintro rfl; exact v (by simp [c])
      refine keep_price p (by simpa [c,ne] using v) ?_ (fun t => ((l _).mp t).1)
      intro t
      exact w ((l _).mpr ⟨t,fun e => safe ⟨by omega,e ▸ t⟩,by omega⟩)
    by_cases k : i+1 < h ∧ a.link i
    · have first := op.resolve_left (not_not.mpr k.2)
      have old : i ∈ starts a h := mem_starts.mpr ⟨⟨sa.low i on,by omega⟩,on,first⟩
      refine transplant (i+2) i (ticket.mpr ⟨_,old,.inl rfl⟩) ?_ (off (by omega))
      intro r j p
      by_cases e : r=i+1
      · rcases p.2 with rfl|⟨rfl,_⟩
        · exact .inr (ticket.mpr ⟨_,old,.inr ⟨e,.inl k.2⟩⟩)
        · exact .inl (by omega)
      exact .inr (good r j p (fun q => e q.1))
    refine subunit fun r j p => good r j p (fun q => k ⟨?_,q.2⟩)
    have := (mem_starts.mp p.1).1.2
    omega
  | give i z on _ _ rear free c new l _ _ =>
    refine subunit fun r j p => ?_
    obtain ⟨x,y,w⟩ := mem_starts.mp p.1
    have ne : r ≠ i+1 := by rintro rfl; exact w (by simpa using new)
    have ne' : r ≠ i := by rintro rfl; exact w ((l _ (by omega) (by omega)).mpr rear)
    refine keep_price p (by simpa [c,ne] using y) ?_ ((l _ ne' ne).mp)
    by_cases e : r-1=i+1
    · intro t; exact sa.left _ (e ▸ t) free
    exact fun t => w ((l _ (by omega) e).mpr t)
  | back i z on um front free c new l _ =>
    have no1 : ¬a.link (i-1) := fun q => sa.left _ q free
    have good (r j : ℤ) (p : Price b h r j) (avoid : j ≠ i-1) : j ∈ charge a h := by
      obtain ⟨x,y,w⟩ := mem_starts.mp p.1
      have ne : r ≠ i := by rintro rfl; exact w new
      by_cases e : r = i-1
      · have := p.2
        have eq : j = i := by rcases this with g|⟨g,_⟩ <;> omega
        have ih : i < h := by
          by_contra q
          have : i = h := by omega
          exact cut z (by rwa [←this]) um (by rwa [←this]) (by rwa [←this])
        exact ticket.mpr ⟨_,mem_starts.mpr ⟨⟨sa.low _ (by simp [on]),ih⟩,by simp [on],no1⟩,.inl eq⟩
      have v : a.cell r ≠ none := by simpa [c,e] using y
      have u : ¬a.link (r-1) := fun t => w ((l _ (by omega) (by omega)).mpr t)
      by_cases g : r=i-2
      · have eq : j=r := by rcases p.2 with k|⟨k,_⟩ <;> omega
        exact ticket.mpr ⟨_,mem_starts.mpr ⟨x,v,u⟩,.inl eq⟩
      exact keep_price p v u ((l _ e g).mp)
    rcases lt_trichotomy i h with lt|e|gt
    · have old : i ∈ starts a h := mem_starts.mpr ⟨⟨sa.low i (by simp [on]),lt⟩,by simp [on],no1⟩
      refine transplant (i-1) (i+1) (ticket.mpr ⟨_,old,.inr ⟨rfl,.inl front⟩⟩)
        (fun r j p => or_iff_not_imp_left.mpr (good r j p)) ?_
      intro h'
      obtain ⟨r,g,v⟩ := ticket.mp h'
      have w := (mem_starts.mp g).2.2
      rcases v with k|⟨k,_⟩
      · exact w ((l _ (by omega) (by omega)).mpr (by rwa [show r-1=i by omega]))
      exact w (by rwa [show r=i by omega])
    · subst e; exact (cut z on um front free).elim
    refine subunit fun r j p => ?_
    by_cases eq : j=i-1
    · obtain ⟨x,y,z⟩ := mem_starts.mp p.1
      have q : j=r+1 := by rcases p.2 with g|⟨g,_⟩ <;> omega
      have e : r ≠ i-1 := by omega
      exact ticket.mpr ⟨_,mem_starts.mpr ⟨x,by simpa [c,e] using y,fun g => z ((l _ (by omega) (by omega)).mpr g)⟩,
        .inr ⟨q,.inr (by omega)⟩⟩
    exact good r j p eq
  | join i _ right c l _ =>
    refine subunit fun r j p => ?_
    obtain ⟨x,y,w⟩ := mem_starts.mp p.1
    have v : a.cell r ≠ none := by rwa [←c]
    have u : ¬a.link (r-1) := fun t => w ((l _).mpr (.inl t))
    by_cases e : r=i
    · by_cases was : a.link i
      · exact keep_price p v u (fun _ => by rwa [e])
      have old : r ∈ starts a h := mem_starts.mpr ⟨x,v,u⟩
      rcases p.2 with q|⟨q,_⟩
      · exact ticket.mpr ⟨_,old,.inl q⟩
      by_cases t : r+1=h
      · exact ticket.mpr ⟨_,old,.inr ⟨q,.inr t⟩⟩
      have e' : i+1 ∈ starts a h := mem_starts.mpr ⟨⟨by omega,by omega⟩,right,by simpa using was⟩
      exact ticket.mpr ⟨_,e',.inl (by omega)⟩
    exact keep_price p v u (fun t => ((l r).mp t).resolve_right e)


structure Dock (Q : ℤ) (P : ℕ) (a : Row) (s b m r : ℤ) : Prop where
  chain : Chain a s b m r
  paid : (m = s ∧ units a Q ≤ P) ∨ (s < m ∧ units a m < P)
  guarded : Guarded a s m r

/-- The chain is over. The edge receded, or a piece is gone. -/
def Withdrawn (Q : ℤ) (P : ℕ) (s : ℤ) (a : Row) : Prop :=
  ∃ e, (∀ i, e ≤ i → a.cell i = none) ∧ s ≤ e ∧ e ≤ s+top ∧
    ((e = s ∧ units a Q ≤ P) ∨ units a Q < P)

theorem Dock.next {Q : ℤ} {P : ℕ} {a c : Row} {s b m r : ℤ} (sa : Sound Q a) (b0 : 0 ≤ b)
    (h : Dock Q P a s b m r) (st : Step a c) :
    (∃ m' r', Dock Q P c s b m' r' ∧ m ≤ m' ∧
      (r' ≤ r ∨ (r' = r+1 ∧ ∃ z, a.cell r = some z ∧ z.mark = false))) ∨ Withdrawn Q P s c := by
  have hc := h.chain
  have all : units c Q ≤ units a Q := units_next sa st Q fun z on _ _ _ => by
    have := sa.high Q (by simp [on]); omega
  have low (sm : s < m) : units c m ≤ units a m := by
    refine units_next sa st m fun z on um lk free => ?_
    have mr : m < r := by
      rcases hc.order.lt_or_eq with q|q
      · exact q
      · subst q; exact (hc.open_end sa lk).elim
    have := h.guarded sm mr (fun q => sa.left _ q free) z on
    rw [um] at this; cases this
  have paid : (m = s ∧ units c Q ≤ P) ∨ (s < m ∧ units c m < P) := by
    rcases h.paid with ⟨e,k⟩|⟨e,k⟩
    · exact .inl ⟨e,all.trans k⟩
    · exact .inr ⟨e,(low e).trans_lt k⟩
  rcases hc.next sa st with k|⟨k,z,on,um,_⟩|⟨_,k⟩|⟨mr,k,behind,lk,dead,ce,l,seen⟩|gone
  · exact .inl ⟨m,r,⟨k,paid,hc.guarded sa b0 k st h.guarded⟩,le_rfl,.inl le_rfl⟩
  · exact .inl ⟨m,r+1,⟨k,paid,hc.guarded sa b0 k st h.guarded⟩,le_rfl,.inr ⟨rfl,z,on,um⟩⟩
  · exact .inl ⟨m,r-1,⟨k,paid,hc.guarded sa b0 k st h.guarded⟩,le_rfl,.inl (by omega)⟩
  · refine .inl ⟨m+1,r,⟨k,.inr ⟨by have := hc.first; omega,?_⟩,fun _ u _ z hz => seen u z hz⟩,by omega,.inl le_rfl⟩
    have sub' (i j : ℤ) (hi : Price c (m+1) i j) :
        i < m ∧ j < m ∧ a.cell i ≠ none ∧ ¬a.link (i-1) ∧ (j=i ∨ (j=i+1 ∧ a.link i)) := by
      obtain ⟨x,y,z⟩ := mem_starts.mp hi.1
      have ne : i ≠ m := by rintro rfl; exact y dead
      have on : a.cell i ≠ none := by rwa [←ce i ne]
      have out : ¬a.link (i-1) := fun q => z ((l _).mpr ⟨q,by omega,by omega⟩)
      rcases hi.2 with eq|⟨eq,f|f⟩
      · exact ⟨by omega,by omega,on,out,.inl eq⟩
      · obtain ⟨fr,_,fl⟩ := (l i).mp f
        exact ⟨by omega,by omega,on,out,.inr ⟨eq,fr⟩⟩
      omega
    have sub : units c (m+1) ≤ units a m := by
      refine subunit fun i j hi => ?_
      obtain ⟨im,_,on,out,way⟩ := sub' i j hi
      exact ticket.mpr ⟨i,mem_starts.mpr ⟨⟨sa.low _ on,im⟩,on,out⟩,
        way.imp_right fun q => ⟨q.1,.inl q.2⟩⟩
    rcases h.paid with ⟨_,k'⟩|⟨_,k'⟩
    · have on := sa.left m lk
      have old : m ∈ starts a Q := mem_starts.mpr ⟨⟨sa.low m on,sa.high m on⟩,on,behind⟩
      have m0 : m ∈ charge a Q := ticket.mpr ⟨m,old,.inl rfl⟩
      have m1 : m+1 ∈ (charge a Q).erase m := Finset.mem_erase.mpr ⟨by omega,
        ticket.mpr ⟨m,old,.inr ⟨rfl,.inl lk⟩⟩⟩
      have less : charge c (m+1) ⊆ ((charge a Q).erase m).erase (m+1) := by
        intro j hj
        obtain ⟨i,hi⟩ := ticket.mp hj
        obtain ⟨_,jm,wi,out,way⟩ := sub' i j hi
        exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_erase.mpr ⟨by omega,
          ticket.mpr ⟨i,mem_starts.mpr ⟨⟨sa.low _ wi,sa.high _ wi⟩,wi,out⟩,
            way.imp_right fun q => ⟨q.1,.inl q.2⟩⟩⟩⟩
      have := Finset.card_le_card less
      have := Finset.card_erase_add_one m1
      have := Finset.card_erase_add_one m0
      unfold units at *
      omega
    · omega
  · refine .inr ⟨m,gone,hc.first,by have := hc.order; have := hc.short sa b0; omega,?_⟩
    rcases paid with ⟨e,k⟩|⟨e,k⟩
    · exact .inl ⟨e,k⟩
    · refine .inr (lt_of_le_of_lt (subunit fun i j hi => ?_) k)
      obtain ⟨x,y,z⟩ := mem_starts.mp hi.1
      have im : i < m := by by_contra q; exact y (gone i (by omega))
      have mQ := sa.high m (by obtain ⟨z,v,_⟩ := hc.cells m le_rfl hc.order; simp [v])
      exact ticket.mpr ⟨_,mem_starts.mpr ⟨⟨x.1,im⟩,y,z⟩,hi.2.imp_right fun r =>
        ⟨r.1,.inl (r.2.resolve_right (by omega))⟩⟩

def Upwards (Q : ℤ) (P : ℕ) (s b p : ℤ) (a : Row) : Prop :=
  ∃ m r, Dock Q P a s b m r ∧ ∀ i z, m ≤ i → i ≤ r → i < p → a.cell i = some z → z.mark = true

/-- A chain with only marked cells, ending at q at the latest. -/
def Falling (Q : ℤ) (P : ℕ) (s b q : ℤ) (a : Row) : Prop :=
  ∃ m r, Dock Q P a s b m r ∧ r ≤ q ∧ ∀ i z, m ≤ i → i ≤ r → a.cell i = some z → z.mark = true

theorem Upwards.next {Q : ℤ} {P : ℕ} {a c : Row} {s b p : ℤ} (sa : Sound Q a) (b0 : 0 ≤ b)
    (h : Upwards Q P s b p a) (st : Step a c) : Upwards Q P s b p c ∨ Withdrawn Q P s c := by
  obtain ⟨m,r,h,k⟩ := h
  rcases h.next sa b0 st with ⟨m',r',h',mm,rr⟩|o
  · refine .inl ⟨m',r',h',fun i w l u ip hw => ?_⟩
    have ir : i ≤ r := by
      rcases rr with rr|⟨rr,z,on,um⟩
      · omega
      · by_contra q
        have := k r z h.chain.order le_rfl (by omega) on
        rw [um] at this; cases this
    obtain ⟨z,hz,_⟩ := h.chain.cells i (by omega) ir
    exact h.chain.kept sa st (by omega) ir hz (k i z (by omega) ir ip hz) hw
  · exact .inr o

theorem Falling.next {Q : ℤ} {P : ℕ} {a c : Row} {s b q : ℤ} (sa : Sound Q a) (b0 : 0 ≤ b)
    (h : Falling Q P s b q a) (st : Step a c) : Falling Q P s b q c ∨ Withdrawn Q P s c := by
  obtain ⟨m,r,h,rq,k⟩ := h
  rcases h.next sa b0 st with ⟨m',r',h',mm,rr⟩|o
  · have ir : r' ≤ r := by
      rcases rr with rr|⟨rr,z,on,um⟩
      · exact rr
      · have := k r z h.chain.order le_rfl on
        rw [um] at this; cases this
    refine .inl ⟨m',r',h',by omega,fun i w l u hw => ?_⟩
    obtain ⟨z,hz,_⟩ := h.chain.cells i (by omega) (by omega)
    exact h.chain.kept sa st (by omega) (by omega) hz (k i z (by omega) (by omega) hz) hw
  · exact .inr o

theorem Upwards.see {Q : ℤ} {P : ℕ} {a : Row} {s b p : ℤ} (sa : Sound Q a) (h : Upwards Q P s b p a) :
    Upwards Q P s b (p+1) a ∨ Waiting a p := by
  obtain ⟨m,r,h,k⟩ := h
  by_cases w : Waiting a p
  · exact .inr w
  refine .inl ⟨m,r,h,fun i z l u ip hz => ?_⟩
  by_cases e : i = p
  · subst e
    by_contra um
    refine w ⟨z,hz,by simpa using um,?_⟩
    rcases u.lt_or_eq with ir|ir
    · obtain ⟨z',a1,a2⟩ := h.chain.cells i l u
      obtain ⟨v,b1,b2⟩ := h.chain.cells (i+1) (by omega) (by omega)
      rw [hz,Option.some.injEq] at a1; subst a1
      exact .inr ⟨v,b1,by omega⟩
    · exact .inl (ir ▸ h.chain.open_end sa)
  · exact k i z l u (by omega) hz

theorem Falling.see {Q : ℤ} {P : ℕ} {a : Row} {s b q : ℤ} (sa : Sound Q a) (h : Falling Q P s b q a) :
    Falling Q P s b (q-1) a ∨ Struck a q := by
  obtain ⟨m,r,h,rq,k⟩ := h
  by_cases e : r = q
  · subst e
    obtain ⟨z,hz,_⟩ := h.chain.cells r h.chain.order le_rfl
    exact .inr ⟨z,hz,k r z h.chain.order le_rfl hz,h.chain.open_end sa⟩
  · exact .inl ⟨m,r,h,by omega,k⟩
variable {Q : ℤ} {M D : ℕ} {x y : ℕ → Row} {tx ty : ℕ → ℤ → Prop} {T : ℕ → ℕ} {N : ℕ}

theorem unmark_units {a : Row} {i : ℤ} {z : Cell} (on : a.cell i = some z) (h : ℤ) :
    units (unmark a i z) h ≤ units a h := by
  refine reset_unit h ?_ rfl
  intro j v
  by_cases e : j=i
  · simp [e,on]
  simpa [unmark,e] using v
/-- Losing the mark on the outermost cell does not hurt the account of a chain. -/
theorem Dock.unmark {P : ℕ} {a : Row} {s b m r : ℤ} {z : Cell} (h : Dock Q P a s b m r) (on : a.cell r = some z) :
    Dock Q P (unmark a r z) s b m r where
  chain := by
    refine ⟨h.chain.first,h.chain.order,fun i l u => ?_,h.chain.links,h.chain.own,fun i l => ?_⟩
    · obtain ⟨w,p,q⟩ := h.chain.cells i l u
      by_cases e : i = r
      · subst e
        rw [on,Option.some.injEq] at p; subst p
        exact ⟨⟨z.lev,false⟩,by simp [Erosion.unmark],q⟩
      · exact ⟨w,by simpa [Erosion.unmark,e] using p,q⟩
    · simpa [Erosion.unmark,show i ≠ r by omega] using h.chain.beyond i l
  paid := h.paid.imp (fun k => ⟨k.1,(unmark_units on _).trans k.2⟩) (fun k => ⟨k.1,(unmark_units on _).trans_lt k.2⟩)
  guarded := fun a' b' c w hw => h.guarded a' b' c w (by simpa [Erosion.unmark,show m ≠ r by omega] using hw)

/-- Nor does it hurt to lose a mark behind the chain. -/
theorem Dock.unmark_low {P : ℕ} {a : Row} {s b m r i : ℤ} {z : Cell} (h : Dock Q P a s b m r) (on : a.cell i = some z)
    (im : i < m) : Dock Q P (Erosion.unmark a i z) s b m r where
  chain := by
    have o := h.chain.order
    refine ⟨h.chain.first,h.chain.order,fun j l u => ?_,h.chain.links,h.chain.own,fun j l => ?_⟩
    · simpa [Erosion.unmark,show j ≠ i by omega] using h.chain.cells j l u
    · simpa [Erosion.unmark,show j ≠ i by omega] using h.chain.beyond j l
  paid := h.paid.imp (fun k => ⟨k.1,(unmark_units on _).trans k.2⟩) (fun k => ⟨k.1,(unmark_units on _).trans_lt k.2⟩)
  guarded := fun a' b' c w hw => h.guarded a' b' c w (by simpa [Erosion.unmark,show m ≠ i by omega] using hw)

theorem Dock.tip {P : ℕ} {a : Row} {s b m r : ℤ} (h : Dock Q P a s b m r) : a.cell r ≠ none := by
  obtain ⟨z,p,_⟩ := h.chain.cells r h.chain.order le_rfl
  simp [p]

theorem Dock.inside {P : ℕ} {a : Row} {s b m r i : ℤ} (h : Dock Q P a s b m r) (on : a.cell i ≠ none) : i ≤ r := by
  by_contra q; exact on (h.chain.beyond i (by omega))

namespace Duel
variable (R : Duel Q M D x y tx ty T N) {P P' : ℕ} {s b s' b' : ℤ}
include R

/-- A last moment contact is at the tip with the facing cell, or behind the chain. -/
theorem edgeTouch {t : ℕ} (tN : t < N) {m r i : ℤ} (h : Dock Q P (x t) s b m r) (k : tx t i) :
    (i = r ∧ (y t).cell (Q-2-i) ≠ none ∧ (y (t+1)).cell (Q-2-i) = none) ∨ i < m := by
  obtain ⟨on,br,k⟩ := R.meetL t tN i k
  have ir := h.inside on
  rcases k with k|⟨k,dead⟩
  · have := h.inside k
    refine .inr ?_
    by_contra q
    exact br (h.chain.links i (by omega) (by omega))
  · have := R.apart t tN.le r _ h.tip k
    exact .inl ⟨by omega,k,dead⟩

theorem budgetUp (b0 : 0 ≤ b) {t : ℕ} (tN : t < N) {p : ℤ} (h : Upwards Q P s b p (x t))
    (safe : ∀ m r, Dock Q P (x t) s b m r → Soft Q (x t) (y t) (tx t) r → p ≤ r) :
    Upwards Q P s b p (x (t+1)) ∨ Withdrawn Q P s (x (t+1)) := by
  obtain ⟨d,sl,st⟩ := R.stepL t tN
  cases sl with
  | none e => subst e; exact h.next (R.left t tN.le) b0 st
  | «at» i z soft on e =>
    subst e
    obtain ⟨m,r,k,l⟩ := h
    rcases R.edgeTouch tN k soft.1 with ⟨rfl,_⟩|im
    · have := safe m i k soft
      refine Upwards.next (unmark_sound (R.left t tN.le) on) b0 ⟨m,i,k.unmark on,fun j w a c jp hw => ?_⟩ st
      exact l j w a c jp (by simpa [Erosion.unmark,show j ≠ i by omega] using hw)
    · refine Upwards.next (unmark_sound (R.left t tN.le) on) b0 ⟨m,r,k.unmark_low on im,fun j w a c jp hw => ?_⟩ st
      exact l j w a c jp (by simpa [Erosion.unmark,show j ≠ i by omega] using hw)

theorem budgetDown (b0 : 0 ≤ b) {t : ℕ} (tN : t < N) {q : ℤ} (h : Falling Q P s b q (x t))
    (safe : ∀ m r, Dock Q P (x t) s b m r → Soft Q (x t) (y t) (tx t) r → q < r) :
    Falling Q P s b q (x (t+1)) ∨ Withdrawn Q P s (x (t+1)) := by
  obtain ⟨d,sl,st⟩ := R.stepL t tN
  cases sl with
  | none e => subst e; exact h.next (R.left t tN.le) b0 st
  | «at» i z soft on e =>
    subst e
    obtain ⟨m,r,k,l,f⟩ := h
    rcases R.edgeTouch tN k soft.1 with ⟨rfl,_⟩|im
    · have := safe m i k soft
      omega
    · refine Falling.next (unmark_sound (R.left t tN.le) on) b0 ⟨m,r,k.unmark_low on im,l,fun j w a c hw => ?_⟩ st
      exact f j w a c (by simpa [Erosion.unmark,show j ≠ i by omega] using hw)

end Duel

theorem Falling.upto {P : ℕ} {a : Row} {s b q p : ℤ} (h : Falling Q P s b q a) : Upwards Q P s b p a := by
  obtain ⟨m,r,k,_,l⟩ := h; exact ⟨m,r,k,fun i z a b _ c => l i z a b c⟩

/-- When slot p is not settled, it lies in the chain. -/
theorem Upwards.reach {P : ℕ} {a : Row} {s b p : ℤ} (h : Upwards Q P s b p a) (n : ¬Upwards Q P s b (p+1) a) :
    ∃ m r, Dock Q P a s b m r ∧ m ≤ p ∧ p ≤ r := by
  obtain ⟨m,r,k,f⟩ := h
  refine ⟨m,r,k,?_,?_⟩ <;> by_contra q <;> exact n ⟨m,r,k,fun i z a c d => f i z a c (by omega)⟩

theorem Upwards.weaken {P : ℕ} {a : Row} {s b p p' : ℤ} (h : Upwards Q P s b p a) (l : p' ≤ p) : Upwards Q P s b p' a := by
  obtain ⟨m,r,k,f⟩ := h; exact ⟨m,r,k,fun i z a b c d => f i z a b (by omega) d⟩
/-- When slot q is not free yet, it is the tip. -/
theorem Falling.reach {P : ℕ} {a : Row} {s b q : ℤ} (h : Falling Q P s b q a) (n : ¬Falling Q P s b (q-1) a) :
    ∃ m, Dock Q P a s b m q := by
  obtain ⟨m,r,k,l,f⟩ := h
  have : r = q := by by_contra e; exact n ⟨m,r,k,by omega,f⟩
  exact ⟨m,this ▸ k⟩
theorem Duel.budgetPhase {Q : ℤ} {M D N : ℕ} {x : ℕ → Row} {T : ℕ → ℕ} (R : Duel Q M D x y tx ty T N) (blank : ∀ v ≤ N, ∀ i, (y v).cell i = none) {P : ℕ} {s b : ℤ}
    (b0 : 0 ≤ b) {t : ℕ} (tN : t ≤ N) (h : Dock Q P (x t) s b s s) :
    ∃ u, t ≤ u ∧ u ≤ N ∧ T u ≤ T t+(top+1)*(M+D) ∧ (Withdrawn Q P s (x u) ∨ u = N) := by
  have up (n : ℕ) : ∃ u, t ≤ u ∧ u ≤ N ∧ T u ≤ T t+n*M ∧
      (Upwards Q P s b (s+n) (x u) ∨ Withdrawn Q P s (x u) ∨ u = N) := by
    induction n with
    | zero => exact ⟨t,le_rfl,tN,by simp,.inl ⟨s,s,h,fun i z l u ip _ => by simp at ip; omega⟩⟩
    | succ n ih =>
      obtain ⟨u,a,c,d,e⟩ := ih
      have more : T t+n*M ≤ T t+(n+1)*M := by nlinarith
      rcases e with e|e|e
      · obtain ⟨v,a',c',d',e'⟩ := stage' (N := N) (A := fun w => Upwards Q P s b (s+n) (x w))
          (B := fun w => Upwards Q P s b (s+n+1) (x w)) (E := fun w => Withdrawn Q P s (x w))
          (W := fun w => Waiting (x w) (s+n))
          (S := fun w => Soft Q (x w) (y w) (tx w) (s+n))
          (fun w l k => R.budgetUp b0 l k (fun m r z u => by
            rcases R.edgeTouch l z u.1 with ⟨_,on,_⟩|low
            · exact absurd (blank _ l.le _) on
            have := z.chain.order; omega))
          (fun w l k => (k.see (R.left w l)).imp_right Or.inr)
          (fun w l k away bad => by
            obtain ⟨m,r,h,m0,_⟩ := k.reach away
            rcases R.edgeTouch l h bad.1 with ⟨_,on,_⟩|low
            · exact absurd (blank _ l.le _) on
            omega)
          (N-u) u (by omega) e
        refine ⟨v,by omega,c',?_,?_⟩
        · have := R.waitL _ _ _ a' c' d'
          nlinarith
        · push_cast; rw [← add_assoc]; exact e'.imp_left And.right
      · exact ⟨u,a,c,d.trans more,.inr (.inl e)⟩
      · exact ⟨u,a,c,d.trans more,.inr (.inr e)⟩
  obtain ⟨u,a,c,d,e⟩ := up (top+1)
  rcases e with e|e|e
  rotate_left
  · exact ⟨u,a,c,by nlinarith,.inl e⟩
  · exact ⟨u,a,c,by nlinarith,.inr e⟩
  have down (n : ℕ) : ∃ v, u ≤ v ∧ v ≤ N ∧ T v ≤ T u+n*D ∧
      (Falling Q P s b (s+top-n) (x v) ∨ Withdrawn Q P s (x v) ∨ v = N) := by
    induction n with
    | zero =>
      obtain ⟨m,r,k,l⟩ := e
      have := k.chain.short (R.left u c) b0
      exact ⟨u,le_rfl,c,by simp,.inl ⟨m,r,k,by simpa using this,
        fun i z p q => l i z p q (by push_cast; omega)⟩⟩
    | succ n ih =>
      obtain ⟨v,a1,c1,d1,e1⟩ := ih
      have more : T u+n*D ≤ T u+(n+1)*D := by nlinarith
      rcases e1 with e1|e1|e1
      · obtain ⟨v',a',c',d',e'⟩ := stage' (N := N) (A := fun w => Falling Q P s b (s+top-n) (x w))
          (B := fun w => Falling Q P s b (s+top-n-1) (x w)) (E := fun w => Withdrawn Q P s (x w))
          (W := fun w => Struck (x w) (s+top-n))
          (S := fun w => tx w (s+top-n))
          (fun w l k => R.budgetDown b0 l k (fun m r z u => by
            rcases R.edgeTouch l z u.1 with ⟨_,on,_⟩|low
            · exact absurd (blank _ l.le _) on
            have := z.chain.order; omega))
          (fun w l k => (k.see (R.left w l)).imp_right Or.inr)
          (fun w l k away bad => by
            obtain ⟨m,h⟩ := k.reach away
            rcases R.edgeTouch l h bad with ⟨_,on,_⟩|low
            · exact absurd (blank _ l.le _) on
            have := h.chain.order; omega)
          (N-v) v (by omega) e1
        refine ⟨v',by omega,c',?_,?_⟩
        · have := R.fallL _ _ _ a' c' d'
          nlinarith
        · push_cast; rw [← sub_sub]; exact e'.imp_left And.right
      · exact ⟨v,a1,c1,d1.trans more,.inr (.inl e1)⟩
      · exact ⟨v,a1,c1,d1.trans more,.inr (.inr e1)⟩
  obtain ⟨v,a1,c1,d1,e1⟩ := down (top+1)
  refine ⟨v,by omega,c1,by nlinarith,?_⟩
  rcases e1 with ⟨m,r,k,l,_⟩|e1
  · have := k.chain.first; have := k.chain.order
    push_cast at l; omega
  · exact e1

theorem Duel.budgetEroded {Q : ℤ} {M D N : ℕ} {x : ℕ → Row} {T : ℕ → ℕ} (R : Duel Q M D x y tx ty T N) (blank : ∀ v ≤ N, ∀ i, (y v).cell i = none)
    (left : ∃ i, (x N).cell i ≠ none) :
    T N ≤ T 0+((top+1)*units (x 0) Q+Q.toNat)*((top+1)*(M+D)) := by
  generalize cost : (top+1)*(M+D) = C
  have main (n : ℕ) : ∀ t ≤ N, ∀ e : ℤ, (∀ i, e ≤ i → (x t).cell i = none) →
      (top+1:ℤ)*units (x t) Q+e ≤ n → T N ≤ T t+n*C := by
    induction n with
    | zero =>
      intro t tN e clear small
      exfalso
      have void : ∀ i, (x t).cell i = none := by
        intro i
        by_contra on
        have := (R.left t tN).low i on
        have : i < e := by by_contra q; exact on (clear i (by omega))
        have : (0:ℤ) ≤ (top+1:ℤ)*units (x t) Q := by positivity
        push_cast at small; omega
      have stay (k : ℕ) : t+k ≤ N → ∀ i, (x (t+k)).cell i = none := by
        induction k with
        | zero => exact fun _ => void
        | succ k ih =>
            intro l
            obtain ⟨d,sl,st⟩ := R.stepL (t+k) (by omega)
            cases sl with
            | none eq => subst d; exact empty_next (ih (by omega)) st
            | «at» i z _ on _ => exact absurd ((ih (by omega)) i) (by rw [on]; simp)
      obtain ⟨i,on⟩ := left
      exact on (by have := stay (N-t) (by omega) i; rwa [show t+(N-t) = N by omega] at this)
    | succ n ih =>
      intro t tN e clear small
      by_cases alive : ∃ i, (x t).cell i ≠ none
      · obtain ⟨s,on,most⟩ := last_cell (p := fun i => (x t).cell i ≠ none) (e := e)
          (fun i on => by by_contra q; exact on (clear i (by omega))) alive
        have se : s < e := by by_contra q; exact on (clear s (by omega))
        obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp on
        have hold : Dock Q (units (x t) Q) (x t) s z.lev s s := by
          refine ⟨⟨le_rfl,le_rfl,fun i a b => ?_,fun i a b => by omega,fun i a b => by omega,fun i a => ?_⟩,
            .inl ⟨rfl,le_rfl⟩,fun q => by omega⟩
          · obtain rfl : i = s := by omega
            exact ⟨z,hz,by simp⟩
          · by_contra q; have := most i q; omega
        obtain ⟨u,a,b,c,d⟩ := R.budgetPhase blank (by positivity) tN hold
        rw [cost] at c
        rcases d with ⟨f,gone,f0,f1,d⟩|d
        · have := ih u b f gone (by
            rcases d with ⟨rfl,d⟩|d
            · have : (units (x u) Q:ℤ) ≤ units (x t) Q := by exact_mod_cast d
              unfold top at *; push_cast at *; omega
            · have : (units (x u) Q:ℤ)+1 ≤ units (x t) Q := by exact_mod_cast d
              unfold top at *; push_cast at *; omega)
          calc T N ≤ _ := this
            _ ≤ _ := by rw [Nat.succ_mul]; omega
        · subst d
          exact c.trans (by rw [Nat.succ_mul]; omega)
      · have void : ∀ i, (x t).cell i = none := fun i => by_contra fun q => alive ⟨i,q⟩
        have := ih t tN 0 (fun i _ => void i) (by
          have : units (x t) Q = 0 := by
            have empty : charge (x t) Q = ∅ := by
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro j hj
              obtain ⟨i,p,_⟩ := ticket.mp hj
              exact (mem_starts.mp p).2.1 (void i)
            simp [units,empty]
          rw [this]; simp)
        exact this.trans (by rw [Nat.succ_mul]; omega)
  have start := main ((top+1)*units (x 0) Q+Q.toNat) 0 (by omega) Q (fun i qi => by
    by_contra on; have := (R.left 0 (by omega)).high i on; omega) (by push_cast; have := Int.self_le_toNat Q; omega)
  exact start


/-- The actual width and physical bill are essential. No assumption of prior decline. -/
structure CreditView (live : Prop) where
  Q : ℤ
  M : ℕ
  D : ℕ
  N : ℕ
  H : ℕ
  x : ℕ → Row
  y : ℕ → Row
  tx : ℕ → ℤ → Prop
  ty : ℕ → ℤ → Prop
  T : ℕ → ℕ
  run : Duel Q M D x y tx ty T N
  blank : ∀ v ≤ N, ∀ i, (y v).cell i = none
  small : Q ≤ 109
  pos : 0 < H
  mark : M ≤ 3200030*H
  die : D ≤ 6100*H
  span : T 0+370000000000*H ≤ T N
  seen : live → ∃ i, (x N).cell i ≠ none

theorem CreditView.absent {live : Prop} (h : CreditView live) : ¬live := by
  intro mem
  have small := h.small
  have q : h.Q.toNat ≤ 109 := by omega
  have limited : units (h.x 0) h.Q ≤ 55 := by
    have ub := units_le (a := h.x 0) (h := h.Q)
    omega
  have le := h.run.budgetEroded h.blank (h.seen mem)
  have a : (top+1)*units (h.x 0) h.Q+h.Q.toNat ≤ 2529 := by unfold top; omega
  have b : (top+1)*(h.M+h.D) ≤ 141069720*h.H := by
    have := h.mark; have := h.die; unfold top; omega
  have pay := h.span.trans (le.trans (Nat.add_le_add_left (Nat.mul_le_mul a b) _))
  have := h.pos; omega
end
end Gacs.Paper.Contested.Erosion

namespace Gacs.Paper.Contested.Erosion
open scoped Classical
/-- A lasting blank on the right, for this restricted row, fixes the cut for every move. -/
theorem Record.pinnedEmpty {Q : ℤ} {M D H N : ℕ} {f : ℕ → Field} {hr hl : ℕ → ℤ → Prop} {T : ℕ → ℕ}
    (R : Record Q M D f hr hl T N) (width : Q = 109) (small : M ≤ 3200030*H) (die : D ≤ 6100*H)
    (pos : 0 < H) (late : T 0+370000000000*H ≤ T N)
    (blank : ∀ t ≤ N, (f t).cell (Q-1) = none) : ∀ i, (f N).cell i = none := by
  have opened (t : ℕ) (h : t ≤ N) : ¬(f t).link (Q-2) := by
    intro p
    have y := view_on.mp ((R.sound t h).right _ p)
    rw [show Q-2+1=Q-1 by omega] at y
    exact y (blank t h)
  have B := R.duel (k:=fun _ => Q-2) (fun t h => ⟨by omega,by omega,opened t h⟩)
    (fun t h => ⟨by omega,by omega,by omega,by omega,opened t h.le,opened _ (by omega),.inl rfl⟩)
  have empty (t : ℕ) (h : t ≤ N) : ∀ i, Q-1 ≤ i → (f t).cell i = none := by
    intro i e
    by_contra live
    have := (R.sound t h).high i (view_on.mpr live)
    exact live (by rw [show i = Q-1 by omega]; exact blank t h)
  intro i
  by_contra live
  have side : i ≤ Q-2 := by_contra fun q => live (empty N le_rfl _ (by omega))
  refine CreditView.absent (live:=True) ?_ True.intro
  refine ⟨Q,M,D,N,H,_,_,_,_,T,B,?_,width.le,pos,small,die,late,fun _ => ⟨i,part_on.mpr ⟨side,live⟩⟩⟩
  intro t h k
  by_contra yes
  obtain ⟨kl,cell⟩ := part_on.mp yes
  apply cell
  simp only [Field.flip,empty t h (Q-1-k) (by omega), Option.map_none]
end Gacs.Paper.Contested.Erosion
