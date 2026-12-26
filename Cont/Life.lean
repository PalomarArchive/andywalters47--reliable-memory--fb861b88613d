module

public import Cont.Shape

/-! The laws of a real row on integer dates, and the row it shows. A birth counts from its read, a death from its commit,
a cleared mark and a lost load from the read. A contact which begins while one partner is already lost does not count. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Erosion
open scoped Classical
noncomputable section

structure Life (Q : ℤ) (G L H M D N : ℕ) where
  on : ℕ → ℤ → Prop
  lev : ℕ → ℤ → ℕ
  mark : ℕ → ℤ → Prop
  touch : ℕ → ℤ → Prop
  /-- A call of a site with its read and its commit. -/
  call : ℤ → ℕ → ℕ → Prop
  /-- The donor of the child born at this date sits to the left. -/
  side : ℕ → ℤ → Prop
  /-- The two special sites, and the commits at which each is retired. -/
  mid : Bool → ℤ
  ret : Bool → ℕ → Prop
  pos : 0 < G
  slack : H ≤ L+G
  wide : G ≤ H
  first : ∀ {n i}, on n i → 0 ≤ i
  last : ∀ {n i}, on n i → i < Q
  small : ∀ {n i}, on n i → lev n i ≤ top
  tight : ∀ {n i}, touch n i → on n i ∧ on n (i+1)
  lasts : ∀ {n i}, H ≤ n → n < N → touch n i → on (n+1) i → on (n+1) (i+1) → touch (n+1) i
  long : ∀ {i u w}, call i u w → u+G ≤ w
  short : ∀ {i u w}, call i u w → w ≤ u+H
  inside : ∀ {i u w}, call i u w → H ≤ u ∧ w ≤ N
  apart : ∀ {i u w u' w'}, call i u w → call i u' w' → w < w' → w ≤ u' ∧ w+L ≤ w'
  same : ∀ {i u u' w}, call i u w → call i u' w → u = u'
  held : ∀ {i u w v}, call i u w → u ≤ v → v < w →
    (on v i ↔ on u i) ∧ lev v i = lev u i ∧ (mark v i ↔ mark u i)
  change : ∀ {i n}, 2*H ≤ n → n < N → (¬∃ u, call i u (n+1)) →
    (on (n+1) i ↔ on n i) ∧ lev (n+1) i = lev n i ∧ (mark (n+1) i ↔ mark n i)
  /-- A load changes only to zero, at a read of a cell which has been settled for some time. -/
  loads : ∀ {i u w}, call i u w → on u i → on w i → lev w i = lev u i ∨ (lev w i = 0 ∧ ¬mark w i ∧
    (i < Q-1 → lev u (i+1) ≤ lev u i ∧ ∀ n, u ≤ n+H → n ≤ u → touch n i) ∧
    (0 < i → lev u (i-1) ≤ lev u i ∧ ∀ n, u ≤ n+H → n ≤ u → touch n (i-1)))
  clean : ∀ {i u w}, call i u w → on u i → on w i → mark u i → ¬mark w i →
    (i < Q-1 → touch u i ∧ lev u (i+1) ≤ lev u i) ∧ (0 < i → touch u (i-1) ∧ lev u (i-1) ≤ lev u i)
  dead : ∀ {i u w}, call i u w → on u i → ¬on w i → (∃ b, i = mid b ∧ ret b w) ∨ (i < Q-1 ∧ ¬touch u i) ∨ (0 < i ∧ ¬touch u (i-1))
  /-- A retirement takes its site away. -/
  gone : ∀ {b v}, 3*H ≤ v → ret b v → ∃ u, call (mid b) u v ∧ on u (mid b) ∧ ¬on v (mid b)
  /-- After a retirement its site does not die again at once. -/
  calm : ∀ {b u w v}, 0 < v → ret b v → v < w → call (mid b) u w → on u (mid b) → ¬on w (mid b) → v+8*H ≤ w
  born : ∀ {i u w}, call i u w → ¬on u i → on w i → ¬mark w i ∧ (∀ n, u ≤ n+H → n ≤ u → ¬on n i) ∧
    ((side w i ∧ lev w i = lev u (i-1)+1 ∧ lev u (i-1) < top ∧ ¬mark u (i-1) ∧ touch w (i-1) ∧
        (∀ n, u ≤ n+H → n ≤ u+4*H → n ≤ N → on n (i-1) ∧
          (touch n (i-2) ∨ (∃ b, i-2 = mid b ∧ ∃ v, ret b v ∧ v ≤ n ∧ u ≤ v+2*H))) ∧
        (0 < lev u (i-1) → w+2*H ≤ N → mark (w+2*H) (i-1) ∨ (∃ b, i-2 = mid b ∧ ∃ v, ret b v ∧ v ≤ w+2*H ∧ u ≤ v+2*H))) ∨
      (¬side w i ∧ lev w i = lev u (i+1)+1 ∧ lev u (i+1) < top ∧ ¬mark u (i+1) ∧ touch w i ∧
        (∀ n, u ≤ n+H → n ≤ u+4*H → n ≤ N → on n (i+1) ∧
          (touch n (i+1) ∨ (∃ b, i+2 = mid b ∧ ∃ v, ret b v ∧ v ≤ n ∧ u ≤ v+2*H))) ∧
        (0 < lev u (i+1) → w+2*H ≤ N → mark (w+2*H) (i+1) ∨ (∃ b, i+2 = mid b ∧ ∃ v, ret b v ∧ v ≤ w+2*H ∧ u ≤ v+2*H))))
  waits : ∀ {i a b}, 2*H ≤ a → a ≤ b → b ≤ N → (∀ n, a ≤ n → n ≤ b → on n i ∧ ¬mark n i ∧
    ¬((i < Q-1 → touch n i ∧ lev n (i+1) ≤ lev n i) ∧ (0 < i → touch n (i-1) ∧ lev n (i-1) ≤ lev n i))) → b ≤ a+M
  falls : ∀ {i a b}, 2*H ≤ a → a ≤ b → b ≤ N → (∀ n, a ≤ n → n ≤ b → on n i ∧ mark n i ∧
    ((i < Q-1 ∧ ¬touch n i) ∨ (0 < i ∧ ¬touch n (i-1)))) → b ≤ a+D

namespace Life
variable {Q : ℤ} {G L H M D N : ℕ}

/-- The mirror image. -/
def flip (l : Life Q G L H M D N) : Life Q G L H M D N where
  on n i := l.on n (Q-1-i)
  lev n i := l.lev n (Q-1-i)
  mark n i := l.mark n (Q-1-i)
  touch n i := l.touch n (Q-2-i)
  call i := l.call (Q-1-i)
  side n i := ¬l.side n (Q-1-i)
  mid b := Q-1-l.mid b
  ret := l.ret
  pos := l.pos
  slack := l.slack
  wide := l.wide
  first h := by have := l.last h; omega
  last h := by have := l.first h; omega
  small h := l.small h
  tight {n i} h := by
    have := l.tight h
    exact ⟨by rw [show Q-1-i = Q-2-i+1 by ring]; exact this.2,by rw [show Q-1-(i+1) = Q-2-i by ring]; exact this.1⟩
  lasts {n i} a b h p q := l.lasts a b h (by rwa [show Q-1-(i+1) = Q-2-i by ring] at q)
    (by rwa [show Q-1-i = Q-2-i+1 by ring] at p)
  long h := l.long h
  short h := l.short h
  inside h := l.inside h
  apart h k := l.apart h k
  same h k := l.same h k
  held h := l.held h
  change := l.change
  loads {i u w} h p q := by
    have := l.loads h p q
    rw [show Q-1-i+1 = Q-1-(i-1) by ring,show Q-1-i-1 = Q-1-(i+1) by ring] at this
    refine this.imp_right fun ⟨a,b,c,d⟩ => ⟨a,b,fun e => ?_,fun e => ?_⟩
    · have := d (by omega); rw [show Q-1-(i+1) = Q-2-i by ring] at this ⊢; exact this
    · have := c (by omega); rwa [show Q-2-(i-1) = Q-1-i by ring]
  clean {i u w} h p q r s := by
    have := l.clean h p q r s
    rw [show Q-1-i+1 = Q-1-(i-1) by ring,show Q-1-i-1 = Q-1-(i+1) by ring] at this
    refine ⟨fun e => ?_,fun e => ?_⟩
    · have := this.2 (by omega); rw [show Q-1-(i+1) = Q-2-i by ring] at this ⊢; exact this
    · have := this.1 (by omega); rwa [show Q-2-(i-1) = Q-1-i by ring]
  dead {i u w} h p q := by
    have := l.dead h p q
    rw [show Q-1-i-1 = Q-2-i by ring] at this
    rw [show Q-2-(i-1) = Q-1-i by ring]
    rcases this with ⟨b,a,r⟩|⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨b,by omega,r⟩
    · exact .inr (.inr ⟨by omega,b⟩)
    · exact .inr (.inl ⟨by omega,b⟩)
  gone {b v} s h := by rw [show Q-1-(Q-1-l.mid b) = l.mid b by ring]; exact l.gone s h
  calm {b u w v} s a x c d e := by
    rw [show Q-1-(Q-1-l.mid b) = l.mid b by ring] at c d e
    exact l.calm s a x c d e
  born {i u w} h p q := by
    have := l.born h p q
    rw [show Q-1-i+1 = Q-1-(i-1) by ring,show Q-1-i-1 = Q-1-(i+1) by ring,show Q-1-i-2 = Q-2-(i+1) by ring] at this
    have c1 : ∀ b, Q-2-(i+1) = l.mid b ↔ i+2 = Q-1-l.mid b := fun b => by omega
    have c2 : ∀ b, Q-1-i+2 = l.mid b ↔ i-2 = Q-1-l.mid b := fun b => by omega
    simp only [c1,c2] at this
    refine ⟨this.1,this.2.1,?_⟩
    rw [show Q-2-(i-1) = Q-1-i by ring,show Q-2-(i-2) = Q-1-(i-1) by ring,show Q-2-i = Q-1-(i+1) by ring]
    simpa only [not_not] using this.2.2.symm
  waits {i a b} x y z h := l.waits (i := Q-1-i) x y z fun n p q => by
    obtain ⟨r,s,t⟩ := h n p q
    refine ⟨r,s,fun ⟨c,d⟩ => t ?_⟩
    rw [show Q-1-i+1 = Q-1-(i-1) by ring] at c
    rw [show Q-1-i-1 = Q-1-(i+1) by ring] at d
    refine ⟨fun e => ?_,fun e => ?_⟩
    · have := d (by omega); rw [show Q-1-(i+1) = Q-2-i by ring] at this ⊢; exact this
    · have := c (by omega); rwa [show Q-2-(i-1) = Q-1-i by ring]
  falls {i a b} x y z h := l.falls (i := Q-1-i) x y z fun n p q => by
    obtain ⟨r,s,t⟩ := h n p q
    refine ⟨r,s,?_⟩
    rw [show Q-2-(i-1) = Q-1-i by ring] at t
    rw [show Q-1-i-1 = Q-2-i by ring]
    rcases t with ⟨c,d⟩|⟨c,d⟩
    · exact .inr ⟨by omega,d⟩
    · exact .inl ⟨by omega,d⟩

variable (l : Life Q G L H M D N)

def dies (i : ℤ) (r c : ℕ) : Prop := l.call i r c ∧ l.on r i ∧ ¬l.on c i
def clears (i : ℤ) (u w : ℕ) : Prop := l.call i u w ∧ l.on u i ∧ l.on w i ∧ l.mark u i ∧ ¬l.mark w i
def births (i : ℤ) (u w : ℕ) : Prop := l.call i u w ∧ ¬l.on u i ∧ l.on w i

/-- The donor sits to the left of the child i. -/
def fromLeft (i : ℤ) (u w : ℕ) : Prop := l.births i u w ∧
  (l.side w i ∧ l.lev w i = l.lev u (i-1)+1 ∧ l.lev u (i-1) < top ∧ ¬l.mark u (i-1) ∧ l.touch w (i-1) ∧
    (∀ n, u ≤ n+H → n ≤ u+4*H → n ≤ N → l.on n (i-1) ∧
      (l.touch n (i-2) ∨ (∃ b, i-2 = l.mid b ∧ ∃ v, l.ret b v ∧ v ≤ n ∧ u ≤ v+2*H))) ∧ (0 < l.lev u (i-1) → w+2*H ≤ N →
      l.mark (w+2*H) (i-1) ∨ (∃ b, i-2 = l.mid b ∧ ∃ v, l.ret b v ∧ v ≤ w+2*H ∧ u ≤ v+2*H)))
def fromRight (i : ℤ) (u w : ℕ) : Prop := l.births i u w ∧
  (¬l.side w i ∧ l.lev w i = l.lev u (i+1)+1 ∧ l.lev u (i+1) < top ∧ ¬l.mark u (i+1) ∧ l.touch w i ∧
    (∀ n, u ≤ n+H → n ≤ u+4*H → n ≤ N → l.on n (i+1) ∧
      (l.touch n (i+1) ∨ (∃ b, i+2 = l.mid b ∧ ∃ v, l.ret b v ∧ v ≤ n ∧ u ≤ v+2*H))) ∧ (0 < l.lev u (i+1) → w+2*H ≤ N →
      l.mark (w+2*H) (i+1) ∨ (∃ b, i+2 = l.mid b ∧ ∃ v, l.ret b v ∧ v ≤ w+2*H ∧ u ≤ v+2*H)))

def here (n : ℕ) (i : ℤ) : Prop := l.on n i ∨ ∃ u w, l.births i u w ∧ u ≤ n ∧ n < w

def load (n : ℕ) (i : ℤ) : ℕ :=
  if h : ∃ w, (∃ u, l.call i u w ∧ u ≤ n ∧ n < w) ∧ l.on w i then l.lev h.choose i else l.lev n i

/-- A partner of the contact i was already lost when the contact began. -/
def late (n : ℕ) (i : ℤ) : Prop :=
  ∃ r c, (l.dies i r c ∨ l.dies (i+1) r c) ∧ r ≤ n ∧ n < c ∧ ¬l.touch r i

def link (n : ℕ) (i : ℤ) : Prop := (l.touch n i ∧ ¬l.late n i) ∨
  (∃ u w, l.fromLeft (i+1) u w ∧ u ≤ n ∧ n < w) ∨ ∃ u w, l.fromRight i u w ∧ u ≤ n ∧ n < w

/-- The mark of i was cleared at a read in a late contact with a lost partner. -/
def hidR (n : ℕ) (i : ℤ) : Prop :=
  ∃ u w r c, l.clears i u w ∧ l.dies (i+1) r c ∧ r < u ∧ u ≤ n ∧ n < c ∧ ¬l.touch r i
def hidL (n : ℕ) (i : ℤ) : Prop :=
  ∃ u w r c, l.clears i u w ∧ l.dies (i-1) r c ∧ r < u ∧ u ≤ n ∧ n < c ∧ ¬l.touch r (i-1)

def plain (n : ℕ) (i : ℤ) : Prop := l.mark n i ∧ ¬∃ u w, l.clears i u w ∧ u ≤ n ∧ n < w
def right (n : ℕ) (i : ℤ) : Prop := l.on n i ∧ (l.plain n i ∨ l.hidR n i)
def left (n : ℕ) (i : ℤ) : Prop := l.on n i ∧ (l.plain n i ∨ l.hidL n i)

/-- The rear at k is lost by a retirement near the birth read at u, or later. -/
def orphan (u n : ℕ) (k : ℤ) : Prop := ∃ b, k = l.mid b ∧ ∃ v, l.ret b v ∧ v ≤ n ∧ u ≤ v+2*H

/-- A gift counts until the rear of the donor is retired. -/
def gave (n : ℕ) (i : ℤ) : Prop := ∃ u w, l.fromLeft (i+1) u w ∧ 2*H ≤ u ∧ u ≤ n ∧ (∀ v, u ≤ v → v ≤ n → l.on v i) ∧
  (∀ v, w ≤ v → v ≤ n → l.on v (i+1)) ∧ ¬l.orphan u n (i-1)
def took (n : ℕ) (i : ℤ) : Prop := ∃ u w, l.fromRight i u w ∧ 2*H ≤ u ∧ u ≤ n ∧ (∀ v, u ≤ v → v ≤ n → l.on v (i+1)) ∧
  (∀ v, w ≤ v → v ≤ n → l.on v i) ∧ ¬l.orphan u n (i+2)

/-- The row shown at a date. -/
def row (n : ℕ) : Shape := ⟨l.here n,l.load n,l.right n,l.left n,l.link n,l.gave n,l.took n⟩

variable {l} {i : ℤ} {n u w r c u' w' : ℕ}

/-- Two calls over one date are the same. -/
theorem uniq (h : l.call i u w) (a : u ≤ n) (b : n < w) (h' : l.call i u' w') (a' : u' ≤ n) (b' : n < w') : u = u' ∧ w = w' := by
  rcases lt_trichotomy w w' with q|rfl|q
  · have := (l.apart h h' q).1; omega
  · exact ⟨l.same h h',rfl⟩
  · have := (l.apart h' h q).1; omega

theorem load_over (h : l.call i u w) (a : u ≤ n) (b : n < w) (o : l.on w i) : l.load n i = l.lev w i := by
  have ex : ∃ w, (∃ u, l.call i u w ∧ u ≤ n ∧ n < w) ∧ l.on w i := ⟨w,⟨u,h,a,b⟩,o⟩
  rw [load,dite_eq_left ex]
  obtain ⟨⟨v,k,x,y⟩,_⟩ := ex.choose_spec
  rw [← (uniq h a b k x y).2]

theorem load_stored (h : ∀ u w, l.call i u w → u ≤ n → n < w → ¬l.on w i) : l.load n i = l.lev n i := by
  rw [load,dite_eq_right]
  rintro ⟨w,⟨u,k,x,y⟩,o⟩
  exact h u w k x y o

/-- Loads only fall, during one life. -/
theorem fall (a : 2*H ≤ u) (b : w ≤ N) (h : u ≤ w) (o : ∀ v, u ≤ v → v ≤ w → l.on v i) :
    l.lev w i ≤ l.lev u i ∧ (0 < l.lev w i → l.lev w i = l.lev u i) := by
  induction w, h using Nat.le_induction with
  | base => exact ⟨le_rfl,fun _ => rfl⟩
  | succ w h ih =>
    have ih := ih (by omega) fun v p q => o v p (by omega)
    have o1 := o (w+1) (by omega) le_rfl
    have o0 := o w h (by omega)
    by_cases k : ∃ r, l.call i r (w+1)
    · obtain ⟨r,k⟩ := k
      have lg := l.long k; have := l.pos
      obtain ⟨x,y,_⟩ := l.held k (show r ≤ w by omega) (by omega)
      rcases l.loads k (x.mp o0) o1 with q|q
      · rw [q,← y]; exact ih
      · exact ⟨by omega,fun p => by omega⟩
    · rw [(l.change (by omega) (by omega) k).2.1]; exact ih

/-- Contacts last. -/
theorem keeps (a : H ≤ u) (b : w ≤ N) (h : u ≤ w) (t : l.touch u i) (o : ∀ v, u ≤ v → v ≤ w → l.on v i)
    (o' : ∀ v, u ≤ v → v ≤ w → l.on v (i+1)) : l.touch w i := by
  induction w, h using Nat.le_induction with
  | base => exact t
  | succ w h ih =>
    exact l.lasts (by omega) (by omega) (ih (by omega) (fun v p q => o v p (by omega)) fun v p q => o' v p (by omega))
      (o _ (by omega) le_rfl) (o' _ (by omega) le_rfl)

theorem dies_on (h : l.dies i r c) (a : r ≤ n) (b : n < c) : l.on n i := (l.held h.1 a b).1.mpr h.2.1

theorem births_off (h : l.births i u w) (a : u ≤ n) (b : n < w) : ¬l.on n i := mt (l.held h.1 a b).1.mp h.2.1

/-- A donor lives on, and so does its rear, unless the rear is retired. -/
theorem donor_right (h : l.fromLeft i u w) (a : u ≤ n+H) (b : n ≤ u+4*H) (k : n ≤ N) :
    l.on n (i-1) ∧ (l.touch n (i-2) ∨ l.orphan u n (i-2)) := h.2.2.2.2.2.2.1 n a b k

theorem donor_left (h : l.fromRight i u w) (a : u ≤ n+H) (b : n ≤ u+4*H) (k : n ≤ N) :
    l.on n (i+1) ∧ (l.touch n (i+1) ∨ l.orphan u n (i+2)) := h.2.2.2.2.2.2.1 n a b k

theorem born_side (h : l.births i u w) : l.fromLeft i u w ∨ l.fromRight i u w :=
  (l.born h.1 h.2.1 h.2.2).2.2.imp (fun q => ⟨h,q⟩) fun q => ⟨h,q⟩

theorem flip_orphan : l.flip.orphan u n i ↔ l.orphan u n (Q-1-i) := by
  have : ∀ b, i = Q-1-l.mid b ↔ Q-1-i = l.mid b := fun b => by omega
  simp only [orphan,flip,this]

theorem flip_births : l.flip.births i u w ↔ l.births (Q-1-i) u w := Iff.rfl
theorem flip_dies : l.flip.dies i u w ↔ l.dies (Q-1-i) u w := Iff.rfl
theorem flip_clears : l.flip.clears i u w ↔ l.clears (Q-1-i) u w := Iff.rfl

theorem flip_fromLeft : l.flip.fromLeft i u w ↔ l.fromRight (Q-1-i) u w := by
  have e : ∀ b, i-2 = Q-1-l.mid b ↔ Q-1-i+2 = l.mid b := fun b => by omega
  simp only [fromLeft,fromRight,flip_births]
  simp only [flip,show Q-1-(i-1) = Q-1-i+1 by ring,show Q-2-(i-1) = Q-1-i by ring,show Q-2-(i-2) = Q-1-i+1 by ring,e]

theorem flip_fromRight : l.flip.fromRight i u w ↔ l.fromLeft (Q-1-i) u w := by
  have e : ∀ b, i+2 = Q-1-l.mid b ↔ Q-1-i-2 = l.mid b := fun b => by omega
  simp only [fromLeft,fromRight,flip_births]
  simp only [flip,e,show Q-1-(i+1) = Q-1-i-1 by ring,show Q-2-(i+1) = Q-1-i-2 by ring,show Q-2-i = Q-1-i-1 by ring,not_not]

theorem flip_late : l.flip.late n i ↔ l.late n (Q-2-i) := by
  simp only [late,flip_dies]
  simp only [flip,show Q-1-i = Q-2-i+1 by ring,show Q-1-(i+1) = Q-2-i by ring]
  simp only [or_comm]

theorem flip_link : l.flip.link n i ↔ l.link n (Q-2-i) := by
  simp only [link,flip_late,flip_fromLeft,flip_fromRight,show Q-1-(i+1) = Q-2-i by ring,show Q-2-i+1 = Q-1-i by ring]
  simp only [flip]
  exact or_congr_right or_comm

theorem flip_hidR : l.flip.hidR n i ↔ l.hidL n (Q-1-i) := by
  simp only [hidR,hidL,flip_dies,flip_clears]
  simp only [flip,show Q-1-(i+1) = Q-1-i-1 by ring,show Q-2-i = Q-1-i-1 by ring]

theorem flip_hidL : l.flip.hidL n i ↔ l.hidR n (Q-1-i) := by
  simp only [hidR,hidL,flip_dies,flip_clears]
  simp only [flip,show Q-1-(i-1) = Q-1-i+1 by ring,show Q-2-(i-1) = Q-1-i by ring]

theorem flip_right : l.flip.right n i ↔ l.left n (Q-1-i) := by
  simp only [right,left,flip_hidR]; rfl

theorem flip_left : l.flip.left n i ↔ l.right n (Q-1-i) := by
  simp only [right,left,flip_hidL]; rfl

theorem flip_gave : l.flip.gave n i ↔ l.took n (Q-2-i) := by
  simp only [gave,took,flip_fromLeft,flip_orphan,show Q-1-(i+1) = Q-2-i by ring,show Q-1-(i-1) = Q-2-i+2 by ring]
  simp only [flip,show Q-1-(i+1) = Q-2-i by ring,show Q-2-i+1 = Q-1-i by ring]

theorem flip_took : l.flip.took n i ↔ l.gave n (Q-2-i) := by
  simp only [gave,took,flip_fromRight,flip_orphan,show Q-2-i+1 = Q-1-i by ring,show Q-1-(i+2) = Q-2-i-1 by ring]
  simp only [flip,show Q-1-(i+1) = Q-2-i by ring]

/-- The mirror image shows the mirrored row. -/
theorem flip_row : (l.flip.row n).field = (l.row n).field.flip Q := by
  simp only [Shape.field,Field.flip,Field.mk.injEq]
  refine ⟨funext fun i => ?_,funext fun i => propext flip_link,funext fun i => propext flip_gave,
    funext fun i => propext flip_took⟩
  by_cases o : l.here n (Q-1-i)
  · have o' : (l.flip.row n).on i := o
    rw [Shape.cell_on o',Shape.cell_on (a := l.row n) o]
    simp only [row,flip_right,flip_left,Option.map_some]
    rfl
  · rw [(Shape.cell_none (a := l.flip.row n)).mpr o,(Shape.cell_none (a := l.row n)).mpr o]; rfl

end Life
end
end Gacs.Paper.SteadyBirth.Erosion
