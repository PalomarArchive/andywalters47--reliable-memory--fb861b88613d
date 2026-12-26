module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! Erosion of an incomplete Member row, on the local rules only.

A row has cells with a healing load and a mark, and links between neighbours. A cell with a link on both sides cannot
die, so the number of linked pieces never increases. Look at the outermost cell on the open side. Everything which is
later beyond it descends from it, with a load one higher per slot. None of these can lose its mark again. So this whole
chain dies in bounded time, also when the outermost cell is lost from behind. Then the edge has receded, or a piece has
gone. No assumption on the direction of a grant and none on the release of a load is used. -/

@[expose] public section

namespace Gacs.Paper.Contested.Erosion
open scoped Classical
noncomputable section

structure Cell where
  lev : ℕ
  mark : Bool

/-- `link i` joins the slots i and i+1. `gave i` says that the present cell i+1 was given by the present cell i, and
`took i` that the present cell i was given by the present cell i+1. -/
structure Row where
  cell : ℤ → Option Cell
  link : ℤ → Prop
  gave : ℤ → Prop
  took : ℤ → Prop

/-- Largest load. -/
def top : ℕ := 43

structure Sound (Q : ℤ) (a : Row) : Prop where
  low : ∀ i, a.cell i ≠ none → 0 ≤ i
  high : ∀ i, a.cell i ≠ none → i < Q
  left : ∀ i, a.link i → a.cell i ≠ none
  right : ∀ i, a.link i → a.cell (i+1) ≠ none
  load : ∀ i z, a.cell i = some z → z.lev ≤ top

/-- One local event, seen from the piece to the left of a lasting break. -/
inductive Step (a b : Row) : Prop
  | idle : b.cell = a.cell → b.link = a.link → b.gave = a.gave → Step a b
  | mark (i z) : a.cell i = some z → b.cell = Function.update a.cell i (some ⟨z.lev,true⟩) →
      b.link = a.link → b.gave = a.gave → Step a b
  /-- Removing a mark, perhaps with the load. It needs a right partner with no higher load. -/
  | clear (i z l) : a.cell i = some z → a.link i → (∀ w, a.cell (i+1) = some w → w.lev ≤ z.lev) →
      b.cell = Function.update a.cell i (some ⟨l,false⟩) → b.link = a.link → b.gave = a.gave → Step a b
  /-- Only a cell with an open side dies. It has announced its death. A donor with a dying rear does not give. So the
  cell in front of it, if it has given further and its child still has a higher load, had the time to see this child
  and is marked. (A child which has released its load gives no such information, and a cell with load zero waits.) -/
  | die (i) : a.cell i ≠ none → (¬a.link i ∨ ¬a.link (i-1)) →
      (a.link i → a.link (i+1) → a.gave (i+1) → ∀ z w, a.cell (i+1) = some z → a.cell (i+2) = some w →
        0 < z.lev → z.lev < w.lev → z.mark = true) →
      b.cell = Function.update a.cell i none → (∀ j, b.link j ↔ a.link j ∧ j ≠ i ∧ j ≠ i-1) →
      (∀ j, b.gave j ↔ a.gave j ∧ j ≠ i ∧ j ≠ i-1) → Step a b
  | give (i z) : a.cell i = some z → z.mark = false → z.lev < top → a.link (i-1) → a.cell (i+1) = none →
      b.cell = Function.update a.cell (i+1) (some ⟨z.lev+1,false⟩) → b.link i →
      (∀ j, j ≠ i → j ≠ i+1 → (b.link j ↔ a.link j)) → b.gave i → (∀ j, j ≠ i → (b.gave j ↔ a.gave j)) → Step a b
  | back (i z) : a.cell i = some z → z.mark = false → a.link i → a.cell (i-1) = none →
      b.cell = Function.update a.cell (i-1) (some ⟨z.lev+1,false⟩) → b.link (i-1) →
      (∀ j, j ≠ i-1 → j ≠ i-2 → (b.link j ↔ a.link j)) → b.gave = a.gave → Step a b
  | join (i) : a.cell i ≠ none → a.cell (i+1) ≠ none → b.cell = a.cell →
      (∀ j, b.link j ↔ a.link j ∨ j = i) → b.gave = a.gave → Step a b

/-- First cells of the pieces, below h. Their number is the number of pieces. -/
def starts (a : Row) (h : ℤ) : Finset ℤ := (Finset.Ico 0 h).filter fun i => a.cell i ≠ none ∧ ¬a.link (i-1)
def pieces (a : Row) (h : ℤ) : ℕ := (starts a h).card

theorem mem_starts {a : Row} {h i : ℤ} : i ∈ starts a h ↔ (0 ≤ i ∧ i < h) ∧ a.cell i ≠ none ∧ ¬a.link (i-1) := by
  simp [starts]

theorem fewer {a b : Row} {h g : ℤ} (k : ∀ i ∈ starts b h, i ∈ starts a g) : pieces b h ≤ pieces a g :=
  Finset.card_le_card k

/-- One new first cell is paid by an old one. -/
theorem swap {a b : Row} {h g : ℤ} (p q : ℤ) (old : q ∈ starts a g)
    (k : ∀ i ∈ starts b h, i = p ∨ (i ∈ starts a g ∧ i ≠ q)) : pieces b h ≤ pieces a g := by
  have sub : starts b h ⊆ insert p ((starts a g).erase q) := by
    intro i hi
    rcases k i hi with e|⟨m,n⟩
    · simp [e]
    · simp [m,n]
  have c := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  have d := Finset.card_erase_add_one old
  unfold pieces
  omega

/-- An open side is needed for a death. Hence no event makes a new piece, below any h at which no cell gives to the
left. -/
theorem no_new {Q : ℤ} {a b : Row} (sa : Sound Q a) (st : Step a b) (h : ℤ)
    (cut : ∀ z, a.cell h = some z → z.mark = false → a.link h → a.cell (h-1) = none → False) :
    pieces b h ≤ pieces a h := by
  cases st with
  | idle c l _ => exact fewer fun i hi => by rwa [mem_starts,c,l,←mem_starts] at hi
  | mark i z on c l _ =>
    refine fewer fun j hj => ?_
    rw [mem_starts,c,l] at hj
    refine mem_starts.mpr ⟨hj.1,?_,hj.2.2⟩
    by_cases e : j = i
    · subst e; simp [on]
    · simpa [e] using hj.2.1
  | clear i z v on _ _ c l _ =>
    refine fewer fun j hj => ?_
    rw [mem_starts,c,l] at hj
    refine mem_starts.mpr ⟨hj.1,?_,hj.2.2⟩
    by_cases e : j = i
    · subst e; simp [on]
    · simpa [e] using hj.2.1
  | die i on op _ c l _ =>
    have old (j : ℤ) (hj : j ∈ starts b h) (e : ¬(j = i+1 ∧ a.link i)) : j ∈ starts a h ∧ j ≠ i := by
      rw [mem_starts,c,l] at hj
      have ne : j ≠ i := by rintro rfl; simp at hj
      refine ⟨mem_starts.mpr ⟨hj.1,by simpa [ne] using hj.2.1,fun q => hj.2.2 ⟨q,?_,by omega⟩⟩,ne⟩
      intro e'
      exact e ⟨by omega,e' ▸ q⟩
    by_cases k : i+1 < h ∧ a.link i
    · have first := op.resolve_left (not_not.mpr k.2)
      refine swap (i+1) i (mem_starts.mpr ⟨⟨sa.low i on,by omega⟩,on,first⟩) fun j hj => ?_
      by_cases e : j = i+1
      · exact .inl e
      · exact .inr (old j hj fun q => e q.1)
    · refine fewer fun j hj => (old j hj fun q => k ⟨?_,q.2⟩).1
      have := (mem_starts.mp hj).1.2
      omega
  | give i z on _ _ rear free c new l _ _ =>
    refine fewer fun j hj => ?_
    rw [mem_starts] at hj
    obtain ⟨x,y,w⟩ := hj
    have ne : j ≠ i+1 := by rintro rfl; exact w (by simpa using new)
    refine mem_starts.mpr ⟨x,by simpa [c,ne] using y,fun q => ?_⟩
    by_cases e : j-1 = i+1
    · exact sa.left _ (e ▸ q) free
    · exact w ((l _ (by omega) e).mpr q)
  | back i z on um front free c new l _ =>
    have no1 : ¬a.link (i-1) := fun q => sa.left _ q free
    have old (j : ℤ) (hj : j ∈ starts b h) (n1 : j ≠ i-1) : j ∈ starts a h ∧ j ≠ i := by
      rw [mem_starts] at hj
      obtain ⟨x,y,w⟩ := hj
      have ne : j ≠ i := by rintro rfl; exact w new
      exact ⟨mem_starts.mpr ⟨x,by simpa [c,n1] using y,
        fun q => w ((l _ (by omega) (by omega)).mpr q)⟩,ne⟩
    rcases lt_trichotomy i h with lt|e|gt
    · refine swap (i-1) i (mem_starts.mpr ⟨⟨sa.low i (by simp [on]),lt⟩,by simp [on],no1⟩) fun j hj => ?_
      by_cases e : j = i-1
      · exact .inl e
      · exact .inr (old j hj e)
    · subst e; exact (cut z on um front free).elim
    · exact fewer fun j hj => (old j hj (by have := (mem_starts.mp hj).1.2; omega)).1
  | join i _ _ c l _ =>
    refine fewer fun j hj => ?_
    rw [mem_starts,c,l] at hj
    exact mem_starts.mpr ⟨hj.1,hj.2.1,fun q => hj.2.2 (.inl q)⟩

/-- The chain from the outermost cell occupies m,…,r. Its loads grow by one per slot from base b at s. -/
structure Chain (a : Row) (s b m r : ℤ) : Prop where
  first : s ≤ m
  order : m ≤ r
  cells : ∀ i, m ≤ i → i ≤ r → ∃ z, a.cell i = some z ∧ (z.lev:ℤ) = b+(i-s)
  links : ∀ i, m ≤ i → i < r → a.link i
  own : ∀ i, m ≤ i → i < r → a.gave i
  beyond : ∀ i, r < i → a.cell i = none

theorem Chain.open_end {Q : ℤ} {a : Row} {s b m r : ℤ} (sa : Sound Q a) (h : Chain a s b m r) : ¬a.link r :=
  fun q => sa.right _ q (h.beyond _ (by omega))

/-- What one event can do to the chain. -/
theorem Chain.next {Q : ℤ} {a c : Row} {s b m r : ℤ} (sa : Sound Q a)
    (h : Chain a s b m r) (st : Step a c) :
    Chain c s b m r ∨
    (Chain c s b m (r+1) ∧ ∃ z, a.cell r = some z ∧ z.mark = false ∧ z.lev < top) ∨
    (m < r ∧ Chain c s b m (r-1)) ∨
    (m < r ∧ Chain c s b (m+1) r ∧ ¬a.link (m-1) ∧ a.link m ∧ c.cell m = none ∧
      (∀ j, j ≠ m → c.cell j = a.cell j) ∧ (∀ j, c.link j ↔ a.link j ∧ j ≠ m ∧ j ≠ m-1) ∧
      (m+1 < r → ∀ z, c.cell (m+1) = some z → z.mark = true)) ∨
    ∀ i, m ≤ i → c.cell i = none := by
  have shut := h.open_end sa
  have higher (i : ℤ) (l : m ≤ i) (u : i < r) (z w : Cell) (hz : a.cell i = some z)
      (hw : a.cell (i+1) = some w) : z.lev < w.lev := by
    obtain ⟨z',e,k⟩ := h.cells i l u.le
    obtain ⟨w',e',k'⟩ := h.cells (i+1) (by omega) (by omega)
    rw [hz,Option.some.injEq] at e; rw [hw,Option.some.injEq] at e'
    subst e e'; omega
  have inside (i : ℤ) (on : a.cell i ≠ none) : i ≤ r := by
    by_contra q; exact on (h.beyond _ (by omega))
  cases st with
  | idle e l g => exact .inl ⟨h.first,h.order,by rw [e]; exact h.cells,by rw [l]; exact h.links,
      by rw [g]; exact h.own,by rw [e]; exact h.beyond⟩
  | mark i z on e l g =>
    have ir := inside i (by simp [on])
    refine .inl ⟨h.first,h.order,fun j x y => ?_,by rw [l]; exact h.links,by rw [g]; exact h.own,fun j x => ?_⟩
    · obtain ⟨w,p,q⟩ := h.cells j x y
      by_cases ji : j = i
      · subst ji
        rw [on,Option.some.injEq] at p
        exact ⟨⟨z.lev,true⟩,by simp [e],by simpa [p] using q⟩
      · exact ⟨w,by simp [e,ji,p],q⟩
    · rw [e,Function.update_of_ne (by omega)]; exact h.beyond j x
  | clear i z l' on lk le e l g =>
    have ir := inside i (by simp [on])
    have im : i < m := by
      by_contra q
      have ne : i ≠ r := by rintro rfl; exact shut lk
      obtain ⟨w,p,_⟩ := h.cells (i+1) (by omega) (by omega)
      have := higher i (by omega) (by omega) z w on p
      have := le w p
      omega
    refine .inl ⟨h.first,h.order,fun j x y => ?_,by rw [l]; exact h.links,by rw [g]; exact h.own,fun j x => ?_⟩
    · rw [e,Function.update_of_ne (by omega)]; exact h.cells j x y
    · rw [e,Function.update_of_ne (by omega)]; exact h.beyond j x
  | die i on op seen e l g =>
    have ir := inside i on
    rcases lt_or_ge i m with im|im
    · refine .inl ⟨h.first,h.order,fun j x y => ?_,fun j x y => ?_,fun j x y => ?_,fun j x => ?_⟩
      · rw [e,Function.update_of_ne (by omega)]; exact h.cells j x y
      · exact (l j).mpr ⟨h.links j x y,by omega,by omega⟩
      · exact (g j).mpr ⟨h.own j x y,by omega,by omega⟩
      · rw [e,Function.update_of_ne (by omega)]; exact h.beyond j x
    by_cases last : i = r
    · subst last
      rcases h.order.lt_or_eq with mr|mr
      · refine .inr (.inr (.inl ⟨mr,h.first,by omega,fun j x y => ?_,fun j x y => ?_,fun j x y => ?_,fun j x => ?_⟩))
        · rw [e,Function.update_of_ne (by omega)]; exact h.cells j x (by omega)
        · exact (l j).mpr ⟨h.links j x (by omega),by omega,by omega⟩
        · exact (g j).mpr ⟨h.own j x (by omega),by omega,by omega⟩
        · by_cases ji : j = i
          · simp [e,ji]
          · rw [e,Function.update_of_ne ji]; exact h.beyond j (by omega)
      · refine .inr (.inr (.inr (.inr fun j x => ?_)))
        by_cases ji : j = i
        · simp [e,ji]
        · rw [e,Function.update_of_ne ji]; exact h.beyond j (by omega)
    · have lk : a.link i := h.links i im (by omega)
      have behind := op.resolve_left (not_not.mpr lk)
      have eq : i = m := by
        by_contra q
        exact behind (h.links (i-1) (by omega) (by omega))
      subst eq
      refine .inr (.inr (.inr (.inl ⟨by omega,⟨by have := h.first; omega,by omega,fun j x y => ?_,fun j x y => ?_,fun j x y => ?_,fun j x => ?_⟩,
        behind,lk,by simp [e],fun j x => by rw [e,Function.update_of_ne x],l,fun u z hz => ?_⟩)))
      · rw [e,Function.update_of_ne (by omega)]; exact h.cells j (by omega) y
      · exact (l j).mpr ⟨h.links j (by omega) y,by omega,by omega⟩
      · exact (g j).mpr ⟨h.own j (by omega) y,by omega,by omega⟩
      · rw [e,Function.update_of_ne (by omega)]; exact h.beyond j x
      · rw [e,Function.update_of_ne (by omega)] at hz
        obtain ⟨w,p,_⟩ := h.cells (i+2) (by omega) (by omega)
        obtain ⟨z0,_,q0⟩ := h.cells i le_rfl h.order
        obtain ⟨z1,p1,q1⟩ := h.cells (i+1) (by omega) (by omega)
        rw [hz,Option.some.injEq] at p1; subst p1
        exact seen lk (h.links _ (by omega) u) (h.own _ (by omega) u) z w hz p (by omega)
          (higher (i+1) (by omega) u z w hz (by rwa [show i+1+1 = i+2 by ring]))
  | give i z on um lt rear free e new l gn g =>
    have ir := inside i (by simp [on])
    by_cases last : i = r
    · subst last
      refine .inr (.inl ⟨⟨h.first,by have := h.order; omega,fun j x y => ?_,fun j x y => ?_,fun j x y => ?_,fun j x => ?_⟩,z,on,um,lt⟩)
      · by_cases ji : j = i+1
        · obtain ⟨w,p,q⟩ := h.cells i h.order le_rfl
          rw [on,Option.some.injEq] at p
          subst p
          exact ⟨⟨z.lev+1,false⟩,by simp [e,ji],by push_cast; omega⟩
        · rw [e,Function.update_of_ne ji]; exact h.cells j x (by omega)
      · by_cases ji : j = i
        · exact ji ▸ new
        · exact (l j ji (by omega)).mpr (h.links j x (by omega))
      · by_cases ji : j = i
        · exact ji ▸ gn
        · exact (g j ji).mpr (h.own j x (by omega))
      · rw [e,Function.update_of_ne (by omega)]; exact h.beyond j (by omega)
    have im : i+1 < m := by
      by_contra q
      obtain ⟨w,p,_⟩ := h.cells (i+1) (by omega) (by omega)
      rw [free] at p; cases p
    refine .inl ⟨h.first,h.order,fun j x y => ?_,fun j x y => ?_,fun j x y => ?_,fun j x => ?_⟩
    · rw [e,Function.update_of_ne (by omega)]; exact h.cells j x y
    · exact (l j (by omega) (by omega)).mpr (h.links j x y)
    · exact (g j (by omega)).mpr (h.own j x y)
    · rw [e,Function.update_of_ne (by omega)]; exact h.beyond j x
  | back i z on um rear free e new l g =>
    have ir := inside i (by simp [on])
    have im : i-1 < m := by
      by_contra q
      obtain ⟨w,p,_⟩ := h.cells (i-1) (by omega) (by omega)
      rw [free] at p; cases p
    refine .inl ⟨h.first,h.order,fun j x y => ?_,fun j x y => ?_,by rw [g]; exact h.own,fun j x => ?_⟩
    · rw [e,Function.update_of_ne (by omega)]; exact h.cells j x y
    · exact (l j (by omega) (by omega)).mpr (h.links j x y)
    · rw [e,Function.update_of_ne (by omega)]; exact h.beyond j x
  | join i _ _ e l g =>
    exact .inl ⟨h.first,h.order,by rw [e]; exact h.cells,fun j x y => (l j).mpr (.inl (h.links j x y)),
      by rw [g]; exact h.own,by rw [e]; exact h.beyond⟩

theorem Chain.kept {Q : ℤ} {a c : Row} {s b m r : ℤ} (sa : Sound Q a) (h : Chain a s b m r) (st : Step a c)
    {i : ℤ} (l : m ≤ i) (u : i ≤ r) {z w : Cell} (hz : a.cell i = some z) (k : z.mark = true)
    (hw : c.cell i = some w) : w.mark = true := by
  have shut := h.open_end sa
  have same (e : c.cell i = a.cell i) : w.mark = true := by
    rw [e,hz,Option.some.injEq] at hw; exact hw ▸ k
  cases st with
  | idle e _ _ => exact same (by rw [e])
  | mark j y on e _ _ =>
    by_cases ij : i = j
    · subst ij; simp [e] at hw; simp [← hw]
    · exact same (by rw [e,Function.update_of_ne ij])
  | clear j y l' on lk le e _ _ =>
    by_cases ij : i = j
    · subst ij
      have ne : i ≠ r := by rintro rfl; exact shut lk
      obtain ⟨y',p,q⟩ := h.cells i l u
      obtain ⟨v,p',q'⟩ := h.cells (i+1) (by omega) (by omega)
      rw [on,Option.some.injEq] at p; subst p
      have := le v p'
      omega
    · exact same (by rw [e,Function.update_of_ne ij])
  | die j _ _ _ e _ _ =>
    by_cases ij : i = j
    · subst ij; simp [e] at hw
    · exact same (by rw [e,Function.update_of_ne ij])
  | give j y _ _ _ _ free e _ _ _ _ =>
    by_cases ij : i = j+1
    · subst ij; rw [hz] at free; cases free
    · exact same (by rw [e,Function.update_of_ne ij])
  | back j y _ _ _ free e _ _ _ =>
    by_cases ij : i = j-1
    · subst ij; rw [hz] at free; cases free
    · exact same (by rw [e,Function.update_of_ne ij])
  | join j _ _ e _ _ => exact same (by rw [e])

/-- After a cut the first cell of the chain has given and is marked, unless it is joined again. -/
def Guarded (a : Row) (s m r : ℤ) : Prop :=
  s < m → m < r → ¬a.link (m-1) → ∀ z, a.cell m = some z → z.mark = true

theorem Chain.guarded {Q : ℤ} {a c : Row} {s b m r r' : ℤ} (sa : Sound Q a) (b0 : 0 ≤ b) (h : Chain a s b m r)
    (h' : Chain c s b m r') (st : Step a c) (g : Guarded a s m r) : Guarded c s m r' := by
  intro sm mr br z hz
  have lk := h'.links m le_rfl mr
  obtain ⟨y,hy,ylev⟩ := h.cells m le_rfl h.order
  by_cases old : a.link (m-1)
  · have other : m ≤ r := h.order
    cases st with
    | idle _ l _ => exact absurd (by rwa [l]) br
    | mark _ _ _ _ l _ => exact absurd (by rwa [l]) br
    | clear _ _ _ _ _ _ _ l _ => exact absurd (by rwa [l]) br
    | die i on op seen e l gv =>
      have im : i ≠ m := by rintro rfl; simp [e] at hz
      have i1 : i = m-1 := by
        by_contra q; exact br ((l _).mpr ⟨old,by omega,by omega⟩)
      subst i1
      rw [e,Function.update_of_ne (by omega)] at hz
      have k1 := ((l m).mp lk).1
      have k2 := ((gv m).mp (h'.own m le_rfl mr)).1
      rw [show m-1+1 = m by ring,show m-1+2 = m+1 by ring] at seen
      rw [hy,Option.some.injEq] at hz
      obtain ⟨w,p,q⟩ := h'.cells (m+1) (by omega) (by omega)
      rw [e,Function.update_of_ne (by omega)] at p
      exact seen old k1 k2 z w (by rw [hy,hz]) p (by subst hz; omega) (by subst hz; omega)
    | give i w on _ _ rear free e new l _ _ =>
      by_cases q : m-1 = i
      · exact absurd (q ▸ new) br
      by_cases q' : m-1 = i+1
      · exact absurd free (q' ▸ sa.left _ old)
      exact absurd ((l _ q q').mpr old) br
    | back i w on _ _ free e new l _ =>
      by_cases q : m-1 = i-1
      · exact absurd (q ▸ new) br
      by_cases q' : m-1 = i-2
      · exact absurd free (by have := sa.right _ old; rwa [q',show i-2+1 = i-1 by ring] at this)
      exact absurd ((l _ q q').mpr old) br
    | join _ _ _ _ l _ => exact absurd ((l _).mpr (.inl old)) br
  · have mr0 : m < r := by
      by_contra q
      have e : r = m := by have := h.order; omega
      subst e
      have shut := h.open_end sa
      have next := h.beyond (r+1) (by omega)
      cases st with
      | idle _ l _ => exact shut (by rwa [l] at lk)
      | mark _ _ _ _ l _ => exact shut (by rwa [l] at lk)
      | clear _ _ _ _ _ _ _ l _ => exact shut (by rwa [l] at lk)
      | die _ _ _ _ _ l _ => exact shut ((l _).mp lk).1
      | give i w on _ _ rear free _ _ l _ _ =>
        by_cases q1 : r = i
        · exact old (q1 ▸ rear)
        by_cases q2 : r = i+1
        · rw [q2,free] at hy; cases hy
        exact shut ((l _ q1 q2).mp lk)
      | back i w on _ _ free _ _ l _ =>
        by_cases q1 : r = i-1
        · rw [q1,free] at hy; cases hy
        by_cases q2 : r = i-2
        · have := h.beyond i (by omega); rw [on] at this; cases this
        exact shut ((l _ q1 q2).mp lk)
      | join i _ up _ l _ =>
        rcases (l _).mp lk with k|k
        · exact shut k
        · exact up (k ▸ next)
    exact h.kept sa st le_rfl h.order hy (g sm mr0 old y hy) hz

/-- The chain together with its account of pieces. P is the count when it started at s. -/
structure Held (Q : ℤ) (P : ℕ) (a : Row) (s b m r : ℤ) : Prop where
  chain : Chain a s b m r
  paid : (m = s ∧ pieces a Q ≤ P) ∨ (s < m ∧ pieces a m < P)
  guarded : Guarded a s m r

/-- The chain is over. The edge receded, or a piece is gone. -/
def Over (Q : ℤ) (P : ℕ) (s : ℤ) (a : Row) : Prop :=
  ∃ e, (∀ i, e ≤ i → a.cell i = none) ∧ s ≤ e ∧ e ≤ s+top ∧
    ((e = s ∧ pieces a Q ≤ P) ∨ pieces a Q < P)

theorem Chain.short {Q : ℤ} {a : Row} {s b m r : ℤ} (sa : Sound Q a) (b0 : 0 ≤ b) (h : Chain a s b m r) :
    r ≤ s+top := by
  obtain ⟨z,p,q⟩ := h.cells r h.order le_rfl
  have := sa.load r z p
  omega

theorem Held.next {Q : ℤ} {P : ℕ} {a c : Row} {s b m r : ℤ} (sa : Sound Q a) (b0 : 0 ≤ b)
    (h : Held Q P a s b m r) (st : Step a c) :
    (∃ m' r', Held Q P c s b m' r' ∧ m ≤ m' ∧
      (r' ≤ r ∨ (r' = r+1 ∧ ∃ z, a.cell r = some z ∧ z.mark = false))) ∨ Over Q P s c := by
  have hc := h.chain
  have all : pieces c Q ≤ pieces a Q := no_new sa st Q fun z on _ _ _ => by
    have := sa.high Q (by simp [on]); omega
  have low (sm : s < m) : pieces c m ≤ pieces a m := by
    refine no_new sa st m fun z on um lk free => ?_
    have mr : m < r := by
      rcases hc.order.lt_or_eq with q|q
      · exact q
      · subst q; exact (hc.open_end sa lk).elim
    have := h.guarded sm mr (fun q => sa.left _ q free) z on
    rw [um] at this; cases this
  have paid : (m = s ∧ pieces c Q ≤ P) ∨ (s < m ∧ pieces c m < P) := by
    rcases h.paid with ⟨e,k⟩|⟨e,k⟩
    · exact .inl ⟨e,all.trans k⟩
    · exact .inr ⟨e,(low e).trans_lt k⟩
  rcases hc.next sa st with k|⟨k,z,on,um,_⟩|⟨_,k⟩|⟨mr,k,behind,lk,dead,ce,l,seen⟩|gone
  · exact .inl ⟨m,r,⟨k,paid,hc.guarded sa b0 k st h.guarded⟩,le_rfl,.inl le_rfl⟩
  · exact .inl ⟨m,r+1,⟨k,paid,hc.guarded sa b0 k st h.guarded⟩,le_rfl,.inr ⟨rfl,z,on,um⟩⟩
  · exact .inl ⟨m,r-1,⟨k,paid,hc.guarded sa b0 k st h.guarded⟩,le_rfl,.inl (by omega)⟩
  · refine .inl ⟨m+1,r,⟨k,.inr ⟨by have := hc.first; omega,?_⟩,fun _ u _ z hz => seen u z hz⟩,by omega,.inl le_rfl⟩
    have sub : pieces c (m+1) ≤ pieces a m := by
      refine fewer fun i hi => ?_
      rw [mem_starts,l] at hi
      obtain ⟨x,y,z⟩ := hi
      have ne : i ≠ m := by rintro rfl; exact y dead
      exact mem_starts.mpr ⟨⟨x.1,by omega⟩,by rwa [←ce i ne],fun q => z ⟨q,by omega,by omega⟩⟩
    rcases h.paid with ⟨_,k'⟩|⟨_,k'⟩
    · have on := sa.left m lk
      have old : m ∈ starts a Q := mem_starts.mpr ⟨⟨sa.low m on,sa.high m on⟩,on,behind⟩
      have less : starts a m ⊆ (starts a Q).erase m := by
        intro i hi
        rw [mem_starts] at hi
        have := sa.high m on
        exact Finset.mem_erase.mpr ⟨by omega,mem_starts.mpr ⟨⟨hi.1.1,by omega⟩,hi.2⟩⟩
      have := Finset.card_le_card less
      have := Finset.card_erase_add_one old
      unfold pieces at *
      omega
    · omega
  · refine .inr ⟨m,gone,hc.first,by have := hc.order; have := hc.short sa b0; omega,?_⟩
    rcases paid with ⟨e,k⟩|⟨e,k⟩
    · exact .inl ⟨e,k⟩
    · refine .inr (lt_of_le_of_lt (fewer fun i hi => ?_) k)
      rw [mem_starts] at hi
      refine mem_starts.mpr ⟨⟨hi.1.1,?_⟩,hi.2⟩
      by_contra q; exact hi.2.1 (gone i (by omega))

/-- Unmarked, with its mark timer running. -/
def Waiting (a : Row) (i : ℤ) : Prop :=
  ∃ z, a.cell i = some z ∧ z.mark = false ∧ (¬a.link i ∨ ∃ w, a.cell (i+1) = some w ∧ z.lev < w.lev)

/-- Marked, with an open side. -/
def Struck (a : Row) (i : ℤ) : Prop := ∃ z, a.cell i = some z ∧ z.mark = true ∧ ¬a.link i

/-- Events 0,…,N, event t+1 at time T (t+1). Only the two local timers are assumed. -/
structure Run (Q : ℤ) (M D : ℕ) (x : ℕ → Row) (T : ℕ → ℕ) (N : ℕ) : Prop where
  sound : ∀ t ≤ N, Sound Q (x t)
  step : ∀ t < N, Step (x t) (x (t+1))
  wait : ∀ i t u, t ≤ u → u ≤ N → (∀ w, t ≤ w → w < u → Waiting (x w) i) → T u ≤ T t+M
  fall : ∀ i t u, t ≤ u → u ≤ N → (∀ w, t ≤ w → w < u → Struck (x w) i) → T u ≤ T t+D

/-- Go on until the next stage, an exit, or the end of the record. -/
theorem stage {N : ℕ} {A B E W : ℕ → Prop} (go : ∀ w < N, A w → A (w+1) ∨ E (w+1))
    (see : ∀ w ≤ N, A w → B w ∨ W w) (n t : ℕ) (e : t+n = N) (h : A t) :
    ∃ u, t ≤ u ∧ u ≤ N ∧ (∀ w, t ≤ w → w < u → W w) ∧ (B u ∨ E u ∨ u = N) := by
  induction n generalizing t with
  | zero => exact ⟨t,le_rfl,by omega,fun w a b => by omega,.inr (.inr (by omega))⟩
  | succ n ih =>
    rcases see t (by omega) h with b|w0
    · exact ⟨t,le_rfl,by omega,fun w a b => by omega,.inl b⟩
    rcases go t (by omega) h with k|k
    · obtain ⟨u,a,b,c,d⟩ := ih (t+1) (by omega) k
      refine ⟨u,by omega,b,fun w p q => ?_,d⟩
      by_cases wt : w = t
      · exact wt ▸ w0
      · exact c w (by omega) q
    · exact ⟨t+1,by omega,by omega,fun w p q => by rwa [show w = t by omega],.inr (.inl k)⟩

/-- A chain in which every cell before p is marked. -/
def Upto (Q : ℤ) (P : ℕ) (s b p : ℤ) (a : Row) : Prop :=
  ∃ m r, Held Q P a s b m r ∧ ∀ i z, m ≤ i → i ≤ r → i < p → a.cell i = some z → z.mark = true

/-- A chain with only marked cells, ending at q at the latest. -/
def Doomed (Q : ℤ) (P : ℕ) (s b q : ℤ) (a : Row) : Prop :=
  ∃ m r, Held Q P a s b m r ∧ r ≤ q ∧ ∀ i z, m ≤ i → i ≤ r → a.cell i = some z → z.mark = true

theorem Upto.next {Q : ℤ} {P : ℕ} {a c : Row} {s b p : ℤ} (sa : Sound Q a) (b0 : 0 ≤ b)
    (h : Upto Q P s b p a) (st : Step a c) : Upto Q P s b p c ∨ Over Q P s c := by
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

theorem Doomed.next {Q : ℤ} {P : ℕ} {a c : Row} {s b q : ℤ} (sa : Sound Q a) (b0 : 0 ≤ b)
    (h : Doomed Q P s b q a) (st : Step a c) : Doomed Q P s b q c ∨ Over Q P s c := by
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

theorem Upto.see {Q : ℤ} {P : ℕ} {a : Row} {s b p : ℤ} (sa : Sound Q a) (h : Upto Q P s b p a) :
    Upto Q P s b (p+1) a ∨ Waiting a p := by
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

theorem Doomed.see {Q : ℤ} {P : ℕ} {a : Row} {s b q : ℤ} (sa : Sound Q a) (h : Doomed Q P s b q a) :
    Doomed Q P s b (q-1) a ∨ Struck a q := by
  obtain ⟨m,r,h,rq,k⟩ := h
  by_cases e : r = q
  · subst e
    obtain ⟨z,hz,_⟩ := h.chain.cells r h.chain.order le_rfl
    exact .inr ⟨z,hz,k r z h.chain.order le_rfl hz,h.chain.open_end sa⟩
  · exact .inl ⟨m,r,h,by omega,k⟩

/-- One chain is over within 44 mark times and 44 deaths. -/
theorem Run.phase {Q : ℤ} {M D N : ℕ} {x : ℕ → Row} {T : ℕ → ℕ} (R : Run Q M D x T N) {P : ℕ} {s b : ℤ}
    (b0 : 0 ≤ b) {t : ℕ} (tN : t ≤ N) (h : Held Q P (x t) s b s s) :
    ∃ u, t ≤ u ∧ u ≤ N ∧ T u ≤ T t+(top+1)*(M+D) ∧ (Over Q P s (x u) ∨ u = N) := by
  have up (n : ℕ) : ∃ u, t ≤ u ∧ u ≤ N ∧ T u ≤ T t+n*M ∧
      (Upto Q P s b (s+n) (x u) ∨ Over Q P s (x u) ∨ u = N) := by
    induction n with
    | zero => exact ⟨t,le_rfl,tN,by simp,.inl ⟨s,s,h,fun i z l u ip _ => by simp at ip; omega⟩⟩
    | succ n ih =>
      obtain ⟨u,a,c,d,e⟩ := ih
      have more : T t+n*M ≤ T t+(n+1)*M := by nlinarith
      rcases e with e|e|e
      · obtain ⟨v,a',c',d',e'⟩ := stage (N := N) (A := fun w => Upto Q P s b (s+n) (x w))
          (B := fun w => Upto Q P s b (s+n+1) (x w)) (E := fun w => Over Q P s (x w))
          (W := fun w => Waiting (x w) (s+n))
          (fun w l k => k.next (R.sound w l.le) b0 (R.step w l)) (fun w l k => k.see (R.sound w l))
          (N-u) u (by omega) e
        refine ⟨v,by omega,c',?_,?_⟩
        · have := R.wait _ _ _ a' c' d'
          nlinarith
        · push_cast; rw [← add_assoc]; exact e'
      · exact ⟨u,a,c,d.trans more,.inr (.inl e)⟩
      · exact ⟨u,a,c,d.trans more,.inr (.inr e)⟩
  obtain ⟨u,a,c,d,e⟩ := up (top+1)
  rcases e with e|e|e
  rotate_left
  · exact ⟨u,a,c,by nlinarith,.inl e⟩
  · exact ⟨u,a,c,by nlinarith,.inr e⟩
  have down (n : ℕ) : ∃ v, u ≤ v ∧ v ≤ N ∧ T v ≤ T u+n*D ∧
      (Doomed Q P s b (s+top-n) (x v) ∨ Over Q P s (x v) ∨ v = N) := by
    induction n with
    | zero =>
      obtain ⟨m,r,k,l⟩ := e
      have := k.chain.short (R.sound u c) b0
      exact ⟨u,le_rfl,c,by simp,.inl ⟨m,r,k,by simpa using this,
        fun i z p q => l i z p q (by push_cast; omega)⟩⟩
    | succ n ih =>
      obtain ⟨v,a1,c1,d1,e1⟩ := ih
      have more : T u+n*D ≤ T u+(n+1)*D := by nlinarith
      rcases e1 with e1|e1|e1
      · obtain ⟨v',a',c',d',e'⟩ := stage (N := N) (A := fun w => Doomed Q P s b (s+top-n) (x w))
          (B := fun w => Doomed Q P s b (s+top-n-1) (x w)) (E := fun w => Over Q P s (x w))
          (W := fun w => Struck (x w) (s+top-n))
          (fun w l k => k.next (R.sound w l.le) b0 (R.step w l)) (fun w l k => k.see (R.sound w l))
          (N-v) v (by omega) e1
        refine ⟨v',by omega,c',?_,?_⟩
        · have := R.fall _ _ _ a' c' d'
          nlinarith
        · push_cast; rw [← sub_sub]; exact e'
      · exact ⟨v,a1,c1,d1.trans more,.inr (.inl e1)⟩
      · exact ⟨v,a1,c1,d1.trans more,.inr (.inr e1)⟩
  obtain ⟨v,a1,c1,d1,e1⟩ := down (top+1)
  refine ⟨v,by omega,c1,by nlinarith,?_⟩
  rcases e1 with ⟨m,r,k,l,_⟩|e1
  · have := k.chain.first; have := k.chain.order
    push_cast at l; omega
  · exact e1

/-- The outermost cell. -/
theorem last_cell {p : ℤ → Prop} {e : ℤ} (above : ∀ i, p i → i < e) (some : ∃ i, p i) :
    ∃ s, p s ∧ ∀ i, p i → i ≤ s := by
  obtain ⟨j,hj⟩ := some
  have ex : ∃ n : ℕ, p (e-n) := ⟨(e-j).toNat,by have := above j hj; rwa [show e-((e-j).toNat:ℤ) = j by omega]⟩
  refine ⟨e-(Nat.find ex:ℕ),Nat.find_spec ex,fun i hi => ?_⟩
  by_contra q
  have ie := above i hi
  exact Nat.find_min ex (m := (e-i).toNat) (by omega) (by rwa [show e-((e-i).toNat:ℤ) = i by omega])

theorem empty_next {a c : Row} (h : ∀ i, a.cell i = none) (st : Step a c) :
    ∀ i, c.cell i = none := by
  cases st with
  | idle e _ _ => rw [e]; exact h
  | mark i _ on _ _ _ => rw [h] at on; cases on
  | clear i _ _ on _ _ _ _ _ => rw [h] at on; cases on
  | die i on _ _ _ _ _ => exact absurd (h i) on
  | give i _ on _ _ _ _ _ _ _ _ _ => rw [h] at on; cases on
  | back i _ on _ _ _ _ _ _ _ => rw [h] at on; cases on
  | join i b _ _ _ _ => exact absurd (h _) b

/-- **Erosion.** With only local events and the two local timers, a row which still has a cell at the end has lasted at
most (44·pieces + Q) chains, each of 44 (M+D). A release of a load at any time is allowed. -/
theorem Run.eroded {Q : ℤ} {M D N : ℕ} {x : ℕ → Row} {T : ℕ → ℕ} (R : Run Q M D x T N)
    (left : ∃ i, (x N).cell i ≠ none) :
    T N ≤ T 0+((top+1)*pieces (x 0) Q+Q.toNat)*((top+1)*(M+D)) := by
  generalize cost : (top+1)*(M+D) = C
  have main (n : ℕ) : ∀ t ≤ N, ∀ e : ℤ, (∀ i, e ≤ i → (x t).cell i = none) →
      (top+1:ℤ)*pieces (x t) Q+e ≤ n → T N ≤ T t+n*C := by
    induction n with
    | zero =>
      intro t tN e clear small
      exfalso
      have void : ∀ i, (x t).cell i = none := by
        intro i
        by_contra on
        have := (R.sound t tN).low i on
        have : i < e := by by_contra q; exact on (clear i (by omega))
        have : (0:ℤ) ≤ (top+1:ℤ)*pieces (x t) Q := by positivity
        push_cast at small; omega
      have stay (k : ℕ) : t+k ≤ N → ∀ i, (x (t+k)).cell i = none := by
        induction k with
        | zero => exact fun _ => void
        | succ k ih => exact fun l => empty_next (ih (by omega)) (R.step (t+k) (by omega))
      obtain ⟨i,on⟩ := left
      exact on (by have := stay (N-t) (by omega) i; rwa [show t+(N-t) = N by omega] at this)
    | succ n ih =>
      intro t tN e clear small
      by_cases alive : ∃ i, (x t).cell i ≠ none
      · obtain ⟨s,on,most⟩ := last_cell (p := fun i => (x t).cell i ≠ none) (e := e)
          (fun i on => by by_contra q; exact on (clear i (by omega))) alive
        have se : s < e := by by_contra q; exact on (clear s (by omega))
        obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp on
        have hold : Held Q (pieces (x t) Q) (x t) s z.lev s s := by
          refine ⟨⟨le_rfl,le_rfl,fun i a b => ?_,fun i a b => by omega,fun i a b => by omega,fun i a => ?_⟩,
            .inl ⟨rfl,le_rfl⟩,fun q => by omega⟩
          · obtain rfl : i = s := by omega
            exact ⟨z,hz,by simp⟩
          · by_contra q; have := most i q; omega
        obtain ⟨u,a,b,c,d⟩ := R.phase (by positivity) tN hold
        rw [cost] at c
        rcases d with ⟨f,gone,f0,f1,d⟩|d
        · have := ih u b f gone (by
            rcases d with ⟨rfl,d⟩|d
            · have : (pieces (x u) Q:ℤ) ≤ pieces (x t) Q := by exact_mod_cast d
              unfold top at *; push_cast at *; omega
            · have : (pieces (x u) Q:ℤ)+1 ≤ pieces (x t) Q := by exact_mod_cast d
              unfold top at *; push_cast at *; omega)
          calc T N ≤ _ := this
            _ ≤ _ := by rw [Nat.succ_mul]; omega
        · subst d
          exact c.trans (by rw [Nat.succ_mul]; omega)
      · have void : ∀ i, (x t).cell i = none := fun i => by_contra fun q => alive ⟨i,q⟩
        have := ih t tN 0 (fun i _ => void i) (by
          have : pieces (x t) Q = 0 := by
            unfold pieces
            rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
            intro i hi
            exact (mem_starts.mp hi).2.1 (void i)
          rw [this]; simp)
        exact this.trans (by rw [Nat.succ_mul]; omega)
  have start := main ((top+1)*pieces (x 0) Q+Q.toNat) 0 (by omega) Q (fun i qi => by
    by_contra on; have := (R.sound 0 (by omega)).high i on; omega) (by push_cast; have := Int.self_le_toNat Q; omega)
  exact start

end
end Gacs.Paper.Contested.Erosion
