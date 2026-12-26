module

public import Cont.Ticks

/-! What the shown row does between two dates, site by site. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Erosion.Life
open scoped Classical
noncomputable section

variable {Q : ℤ} {G L H M D N : ℕ} {l : Life Q G L H M D N} {i : ℤ} {n u w r c : ℕ}

def died (l : Life Q G L H M D N) (m : ℕ) (i : ℤ) : Prop := ∃ r, l.dies i r m
def kid (l : Life Q G L H M D N) (m : ℕ) (i : ℤ) : Prop := ∃ w, l.births i m w
def fresh (l : Life Q G L H M D N) (n : ℕ) (i : ℤ) : Prop := l.on n i ∧ l.on (n+1) i ∧ ¬l.mark n i ∧ l.mark (n+1) i
def dropR (l : Life Q G L H M D N) (n : ℕ) (i : ℤ) : Prop := l.on (n+1) i ∧ l.hidR n i ∧ l.died (n+1) (i+1)
def dropL (l : Life Q G L H M D N) (n : ℕ) (i : ℤ) : Prop := l.on (n+1) i ∧ l.hidL n i ∧ l.died (n+1) (i-1)

theorem died_on (h : l.died (n+1) i) : l.on n i := by
  obtain ⟨r,h⟩ := h
  have := l.long h.1; have := l.pos
  exact dies_on h (by omega) (by omega)

theorem died_off (h : l.died n i) : ¬l.on n i := h.choose_spec.2.2

theorem lost (s : 2*H ≤ n) (k : n < N) (o : l.on n i) (o' : ¬l.on (n+1) i) : l.died (n+1) i := by
  by_contra g
  by_cases c : ∃ u, l.call i u (n+1)
  · obtain ⟨u,c⟩ := c
    have := l.long c; have := l.pos
    exact g ⟨u,c,(l.held c (show u ≤ n by omega) (by omega)).1.mp o,o'⟩
  · exact o' ((l.change s k c).1.mpr o)

theorem come (s : 2*H ≤ n) (k : n < N) (o : ¬l.on n i) (o' : l.on (n+1) i) : ∃ u, l.births i u (n+1) ∧ u ≤ n := by
  by_cases c : ∃ u, l.call i u (n+1)
  · obtain ⟨u,c⟩ := c
    have := l.long c; have := l.pos
    exact ⟨u,⟨c,mt (l.held c (show u ≤ n by omega) (by omega)).1.mpr o,o'⟩,by omega⟩
  · exact absurd ((l.change s k c).1.mp o') o

theorem kid_new (h : l.kid (n+1) i) : ¬l.here n i := by
  obtain ⟨w,h⟩ := h
  have po := l.pos; have wi := l.wide; have lg := l.long h.1
  rintro (o|⟨u,w',b,x,y⟩)
  · exact (l.born h.1 h.2.1 h.2.2).2.1 n (by omega) (by omega) o
  · rcases (show n+1 ≤ w' from y).eq_or_lt with q|q
    · exact h.2.1 (q ▸ b.2.2)
    · have := (uniq b.1 (show u ≤ n+1 by omega) q h.1 le_rfl (by omega)).1; omega

theorem here_next (s : 2*H ≤ n) (k : n < N) : l.here (n+1) i ↔ (l.here n i ∧ ¬l.died (n+1) i) ∨ l.kid (n+1) i := by
  constructor
  · rintro (o|⟨u,w,b,x,y⟩)
    · refine .inl ⟨?_,fun d => died_off d o⟩
      by_cases o' : l.on n i
      · exact .inl o'
      · obtain ⟨u,b,x⟩ := come s k o' o
        exact .inr ⟨u,_,b,x,by omega⟩
    · rcases x.eq_or_lt with q|q
      · exact .inr ⟨w,q ▸ b⟩
      · exact .inl ⟨.inr ⟨u,w,b,by omega,by omega⟩,fun d => births_off b (by omega) (by omega) (died_on d)⟩
  · rintro (⟨o|⟨u,w,b,x,y⟩,d⟩|⟨w,b⟩)
    · exact .inl (by_contra fun g => d (lost s k o g))
    · rcases (show n+1 ≤ w from y).eq_or_lt with q|q
      · exact .inl (q ▸ b.2.2)
      · exact .inr ⟨u,w,b,by omega,q⟩
    · have := l.long b.1; have := l.pos
      exact .inr ⟨n+1,w,b,le_rfl,by omega⟩

/-- A surviving cell which reads at this date is really there. -/
theorem read_on (s : 2*H ≤ n) (k : n < N) (h : l.here n i) (d : ¬l.died (n+1) i) (c : l.call i (n+1) w) : l.on (n+1) i := by
  have := l.long c; have := l.pos
  rcases h with o|⟨u,w',b,x,y⟩
  · exact by_contra fun g => d (lost s k o g)
  · rcases (show n+1 ≤ w' from y).eq_or_lt with q|q
    · exact q ▸ b.2.2
    · have := (uniq b.1 (show u ≤ n+1 by omega) q c le_rfl (by omega)).1; omega

theorem load_same (s : 2*H ≤ n) (k : n < N) (nr : ¬∃ w, l.call i (n+1) w ∧ l.on w i) (h : l.here n i) (d : ¬l.died (n+1) i) :
    l.load (n+1) i = l.load n i := by
  have po := l.pos
  by_cases p : ∃ u w, l.call i u w ∧ u ≤ n ∧ n < w
  · obtain ⟨u,w,c,x,y⟩ := p
    rcases (show n+1 ≤ w from y).eq_or_lt with q|q
    · subst q
      have o : l.on (n+1) i := by
        rcases h with o|⟨u',w',b,x',y'⟩
        · exact by_contra fun g => d (lost s k o g)
        · rw [(uniq c x y b.1 x' y').2]; exact b.2.2
      rw [load_over c x y o,load_stored]
      intro u' w' c' x' y' o'
      rcases x'.eq_or_lt with e|e
      · exact nr ⟨w',e ▸ c',o'⟩
      · have := (uniq c x y c' (by omega) (by omega)).2; omega
    · by_cases o : l.on w i
      · rw [load_over c x y o,load_over c (by omega) q o]
      · have st (v) (a : u ≤ v) (b : v < w) : l.load v i = l.lev v i :=
          load_stored fun u' w' c' x' y' => by rw [← (uniq c a b c' x' y').2]; exact o
        rw [st n x y,st (n+1) (by omega) q,(l.held c x y).2.1,(l.held c (by omega) q).2.1]
  · push Not at p
    have nc : ¬∃ u, l.call i u (n+1) := fun ⟨u,c⟩ => by have := p u _ c; have := l.long c; omega
    rw [load_stored fun u w c x y => absurd (p u w c x) (by omega),load_stored,(l.change s k nc).2.1]
    intro u' w' c' x' y' o'
    rcases x'.eq_or_lt with e|e
    · exact nr ⟨w',e ▸ c',o'⟩
    · exact absurd (p u' w' c' (by omega)) (by omega)

theorem load_down (s : 2*H ≤ n) (k : n < N) (h : l.here n i) (d : ¬l.died (n+1) i) : l.load (n+1) i ≤ l.load n i := by
  by_cases r : ∃ w, l.call i (n+1) w ∧ l.on w i
  · obtain ⟨w,c,_⟩ := r
    have o := read_on s k h d c
    have := load_read (by have := l.pos; omega) c o
    rw [show n+1-1 = n by omega] at this
    rw [this]; exact load_le o
  · exact (load_same s k r h d).le

theorem load_top (h : l.here n i) : l.load n i ≤ top := by
  by_cases p : ∃ u w, l.call i u w ∧ u ≤ n ∧ n < w ∧ l.on w i
  · obtain ⟨u,w,c,x,y,o⟩ := p
    rw [load_over c x y o]; exact l.small o
  · push Not at p
    rw [load_stored fun u w c x y => p u w c x y]
    rcases h with o|⟨u,w,b,x,y⟩
    · exact l.small o
    · exact absurd b.2.2 (p u w b.1 x y)

theorem here_range (h : l.here n i) : 0 ≤ i ∧ i < Q := by
  rcases h with o|⟨u,w,b,_⟩
  · exact ⟨l.first o,l.last o⟩
  · exact ⟨l.first b.2.2,l.last b.2.2⟩

/-- A mark set between two dates has its commit there. -/
theorem set_call (s : 2*H ≤ w) (wm : w ≤ n) (k : n ≤ N) (a : ¬l.mark w i) (b : l.mark n i) : ∃ u v, l.call i u v ∧ w < v ∧ v ≤ n := by
  by_contra! g
  have : ∀ v, w ≤ v → v ≤ n → ¬l.mark v i := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => exact fun _ => a
    | succ v hv ih =>
      intro q
      have nc : ¬∃ u, l.call i u (v+1) := by
        rintro ⟨u,c⟩
        have := g u _ c (by omega)
        omega
      rw [(l.change (by omega) (by omega) nc).2.2]
      exact ih (by omega)
  exact this n wm le_rfl b

theorem right_next (s : 3*H ≤ n) (k : n < N) (d : ¬l.died (n+1) i) :
    l.right (n+1) i ↔ ((l.right n i ∨ l.fresh n i) ∧ ¬l.dropR n i) ∧ ¬((∃ w, l.clears i (n+1) w) ∧ ¬l.hidR (n+1) i) := by
  have po := l.pos; have wi := l.wide; have sl := l.slack
  by_cases om : l.on (n+1) i
  swap
  · have on : ¬l.on n i := fun o => d (lost (by omega) k o om)
    exact ⟨fun q => absurd q.1 om,fun q => absurd (q.1.1.elim And.left And.left) on⟩
  by_cases on : l.on n i
  swap
  · -- a new cell
    obtain ⟨x,b,xn⟩ := come (by omega) k on om
    have bn := l.born b.1 b.2.1 b.2.2
    refine ⟨?_,fun q => absurd (q.1.1.elim And.left And.left) on⟩
    rintro ⟨_,⟨mk,_⟩|⟨u,w,r,c,cl,di,ru,un,nc,_⟩⟩
    · exact absurd mk bn.1
    have sd := l.short di.1; have lc := l.long cl.1
    rcases un.eq_or_lt with e|e
    · exact absurd (e ▸ cl.2.2.2.1) bn.1
    rcases lt_trichotomy w (n+1) with q|q|q
    · exact absurd cl.2.2.1 (bn.2.1 w (by omega) (l.apart cl.1 b.1 q).1)
    · subst q; exact absurd (l.same cl.1 b.1 ▸ cl.2.1) b.2.1
    · exact absurd ((uniq cl.1 (by omega) (by omega) b.1 xn (by omega)).1 ▸ cl.2.1) b.2.1
  have mark_up (q : l.mark n i) (np : ¬∃ u w, l.clears i u w ∧ u ≤ n ∧ n < w) : l.mark (n+1) i := by
    by_contra g
    by_cases c : ∃ u, l.call i u (n+1)
    · obtain ⟨u,c⟩ := c
      have lc := l.long c
      obtain ⟨e,_,f⟩ := l.held c (show u ≤ n by omega) (by omega)
      exact np ⟨u,_,⟨c,e.mp on,om,f.mp q,g⟩,by omega,by omega⟩
    · exact g ((l.change (by omega) k c).2.2.mpr q)
  have mark_down (q : l.mark (n+1) i) (np : ∀ u w, l.clears i u w → u ≤ n → n+1 < w → False) : l.right n i ∨ l.fresh n i := by
    by_cases g : l.mark n i
    · refine .inl ⟨on,.inl ⟨g,?_⟩⟩
      rintro ⟨u,w,cl,x,y⟩
      rcases (show n+1 ≤ w from y).eq_or_lt with e|e
      · exact cl.2.2.2.2 (e ▸ q)
      · exact np u w cl x e
    · exact .inr ⟨on,om,g,q⟩
  constructor
  · rintro ⟨_,⟨mk,np⟩|hid⟩
    · refine ⟨⟨mark_down mk fun u w cl x y => np ⟨u,w,cl,by omega,y⟩,?_⟩,fun ⟨⟨w,cl⟩,_⟩ => np ⟨_,w,cl,le_rfl,by have := l.long cl.1; omega⟩⟩
      rintro ⟨_,⟨u,w,r,c,cl,di,ru,un,nc,_⟩,⟨r',di'⟩⟩
      have sd := l.short di.1; have lc := l.long cl.1
      have ld := l.long di'.1
      obtain ⟨_,rfl⟩ := uniq di.1 (show r ≤ n by omega) nc di'.1 (by omega) (by omega)
      rcases lt_trichotomy w (n+1) with q|q|q
      · obtain ⟨u2,w2,c2,a,b⟩ := set_call (show 2*H ≤ w by omega) q.le k cl.2.2.2.2 mk
        have := (l.apart cl.1 c2 a).2
        omega
      · exact cl.2.2.2.2 (q ▸ mk)
      · exact np ⟨u,w,cl,by omega,q⟩
    · obtain ⟨u,w,r,c,cl,di,ru,un,nc,t⟩ := hid
      refine ⟨⟨?_,?_⟩,fun g => g.2 ⟨u,w,r,c,cl,di,ru,un,nc,t⟩⟩
      · rcases un.eq_or_lt with e|e
        · subst e
          refine mark_down cl.2.2.2.1 fun u2 w2 cl2 x y => ?_
          have := (uniq cl2.1 (show u2 ≤ n+1 by omega) y cl.1 le_rfl (by have := l.long cl.1; omega)).1
          omega
        · exact .inl ⟨on,.inr ⟨u,w,r,c,cl,di,ru,by omega,by omega,t⟩⟩
      · rintro ⟨_,_,r',di'⟩
        have ld := l.long di'.1
        have := (uniq di.1 (show r ≤ n by omega) (by omega) di'.1 (by omega) (by omega)).2
        omega
  · rintro ⟨⟨h,nd⟩,ncl⟩
    refine ⟨om,?_⟩
    have fin (mk : l.mark (n+1) i) (np : ∀ u w, l.clears i u w → u ≤ n → n+1 < w → False) : l.plain (n+1) i ∨ l.hidR (n+1) i := by
      by_cases hh : l.hidR (n+1) i
      · exact .inr hh
      refine .inl ⟨mk,?_⟩
      rintro ⟨u,w,cl,x,y⟩
      rcases x.eq_or_lt with e|e
      · exact ncl ⟨⟨w,e ▸ cl⟩,hh⟩
      · exact np u w cl (by omega) y
    rcases h with ⟨_,⟨mk,np⟩|⟨u,w,r,c,cl,di,ru,un,nc,t⟩⟩|⟨_,_,nm,mk⟩
    · exact fin (mark_up mk np) fun u w cl x y => np ⟨u,w,cl,x,by omega⟩
    · rcases (show n+1 ≤ c from nc).eq_or_lt with e|e
      · exact absurd ⟨om,⟨u,w,r,c,cl,di,ru,un,nc,t⟩,r,e ▸ di⟩ nd
      · exact .inr ⟨u,w,r,c,cl,di,ru,by omega,e,t⟩
    · refine fin mk fun u w cl x y => nm ((l.held cl.1 x (by omega)).2.2.mpr cl.2.2.2.1)

theorem flip_here : l.flip.here n i ↔ l.here n (Q-1-i) := Iff.rfl
theorem flip_load : l.flip.load n i = l.load n (Q-1-i) := rfl
theorem flip_died : l.flip.died n i ↔ l.died n (Q-1-i) := Iff.rfl
theorem flip_fresh : l.flip.fresh n i ↔ l.fresh n (Q-1-i) := Iff.rfl
theorem flip_dropR : l.flip.dropR n i ↔ l.dropL n (Q-1-i) := by
  simp only [dropR,dropL,flip_hidR,flip_died,show Q-1-(i+1) = Q-1-i-1 by ring]; rfl

theorem back' (i : ℤ) : Q-1-(Q-1-i) = i := by ring

theorem left_next (s : 3*H ≤ n) (k : n < N) (d : ¬l.died (n+1) i) :
    l.left (n+1) i ↔ ((l.left n i ∨ l.fresh n i) ∧ ¬l.dropL n i) ∧ ¬((∃ w, l.clears i (n+1) w) ∧ ¬l.hidL (n+1) i) := by
  have := right_next (l := l.flip) (i := Q-1-i) s k (by rwa [flip_died,back'])
  simpa only [flip_right,flip_fresh,flip_dropR,flip_clears,flip_hidR,back'] using this

theorem link_here (k : n ≤ N) (h : l.link n i) : l.here n i ∧ l.here n (i+1) := by
  rcases h with ⟨t,_⟩|⟨u,w,b,x,y⟩|⟨u,w,b,x,y⟩
  · exact ⟨.inl (l.tight t).1,.inl (l.tight t).2⟩
  · have := l.short b.1.1
    have := (donor_right b (show u ≤ n+H by omega) (by omega) k).1
    rw [show i+1-1 = i by ring] at this
    exact ⟨.inl this,.inr ⟨u,w,b.1,x,y⟩⟩
  · have := l.short b.1.1
    exact ⟨.inr ⟨u,w,b.1,x,y⟩,.inl (donor_left b (show u ≤ n+H by omega) (by omega) k).1⟩

/-- A link between two real cells is a timely contact. -/
theorem link_real (o : l.on n i) (o' : l.on n (i+1)) (h : l.link n i) : l.touch n i ∧ ¬l.late n i := by
  rcases h with h|⟨u,w,b,x,y⟩|⟨u,w,b,x,y⟩
  · exact h
  · exact absurd o' (births_off b.1 x y)
  · exact absurd o (births_off b.1 x y)

theorem link_next (s : 2*H ≤ n) (k : n < N) (h : l.link n i) (d : ¬l.died (n+1) i) (d' : ¬l.died (n+1) (i+1)) :
    l.link (n+1) i := by
  have wi := l.wide; have po := l.pos
  rcases h with ⟨t,la⟩|⟨u,w,b,x,y⟩|⟨u,w,b,x,y⟩
  · have o1 : l.on (n+1) i := by_contra fun g => d (lost s k (l.tight t).1 g)
    have o2 : l.on (n+1) (i+1) := by_contra fun g => d' (lost s k (l.tight t).2 g)
    have t' := l.lasts (by omega) k t o1 o2
    refine .inl ⟨t',?_⟩
    rintro ⟨r,c,di,a,b,z⟩
    rcases a.eq_or_lt with e|e
    · exact z (e ▸ t')
    · exact la ⟨r,c,di,by omega,by omega,z⟩
  · have sb := l.short b.1.1
    rcases (show n+1 ≤ w from y).eq_or_lt with q|q
    swap
    · exact .inr (.inl ⟨u,w,b,by omega,q⟩)
    subst q
    have t := b.2.2.2.2.2.1
    rw [show i+1-1 = i by ring] at t
    refine .inl ⟨t,?_⟩
    rintro ⟨r,c,di,a,e,z⟩
    rcases a.eq_or_lt with q|q
    · exact z (q ▸ t)
    rcases di with di|di
    · have := l.short di.1
      have := (donor_right b (show u ≤ c+H by omega) (by omega) (l.inside di.1).2).1
      rw [show i+1-1 = i by ring] at this
      exact di.2.2 this
    · have := (uniq b.1.1 x y di.1 (by omega) (by omega)).2; omega
  · have sb := l.short b.1.1
    rcases (show n+1 ≤ w from y).eq_or_lt with q|q
    swap
    · exact .inr (.inr ⟨u,w,b,by omega,q⟩)
    subst q
    have t := b.2.2.2.2.2.1
    refine .inl ⟨t,?_⟩
    rintro ⟨r,c,di,a,e,z⟩
    rcases a.eq_or_lt with q|q
    · exact z (q ▸ t)
    rcases di with di|di
    · have := (uniq b.1.1 x y di.1 (by omega) (by omega)).2; omega
    · have := l.short di.1
      exact di.2.2 (donor_left b (show u ≤ c+H by omega) (by omega) (l.inside di.1).2).1

def kidL (l : Life Q G L H M D N) (m : ℕ) (i : ℤ) : Prop := ∃ w, l.fromLeft i m w
def kidR (l : Life Q G L H M D N) (m : ℕ) (i : ℤ) : Prop := ∃ w, l.fromRight i m w

theorem kid_iff : l.kid n i ↔ l.kidL n i ∨ l.kidR n i := by
  constructor
  · rintro ⟨w,b⟩
    exact (born_side b).imp (fun q => ⟨w,q⟩) fun q => ⟨w,q⟩
  · rintro (⟨w,b⟩|⟨w,b⟩) <;> exact ⟨w,b.1⟩

theorem link_right_kid (h : l.kid n (i+1)) : l.link n i ↔ l.kidL n (i+1) := by
  obtain ⟨w,b⟩ := h
  have lb := l.long b.1; have po := l.pos
  constructor
  · rintro (⟨t,_⟩|⟨u,w',b',x,y⟩|⟨u,w',b',x,y⟩)
    · exact absurd (l.tight t).2 b.2.1
    · obtain ⟨rfl,rfl⟩ := uniq b'.1.1 x y b.1 le_rfl (by omega)
      exact ⟨_,b'⟩
    · have sb := l.short b'.1.1
      have ib := (l.inside b'.1.1).2
      exact absurd (donor_left b' (show u ≤ n+H by omega) (by omega) (by omega)).1 b.2.1
  · rintro ⟨w',b'⟩
    have := l.long b'.1.1
    exact .inr (.inl ⟨n,w',b',le_rfl,by omega⟩)

theorem link_left_kid (h : l.kid n i) : l.link n i ↔ l.kidR n i := by
  have := link_right_kid (l := l.flip) (n := n) (i := Q-2-i) (by
    obtain ⟨w,b⟩ := h
    exact ⟨w,by rw [flip_births,show Q-1-(Q-2-i+1) = i by ring]; exact b⟩)
  rw [flip_link,show Q-2-(Q-2-i) = i by ring] at this
  rw [this]
  simp only [kidL,kidR,flip_fromLeft,show Q-1-(Q-2-i+1) = i by ring]

/-- The gifts which outlive the next date as far as retirements go. -/
def keepL (l : Life Q G L H M D N) (n : ℕ) (i : ℤ) : Prop := l.gave n i ∧ ¬∃ b, i-1 = l.mid b ∧ l.ret b (n+1)
def keepR (l : Life Q G L H M D N) (n : ℕ) (i : ℤ) : Prop := l.took n i ∧ ¬∃ b, i+2 = l.mid b ∧ l.ret b (n+1)

theorem orphan_next {t : ℤ} (h : u ≤ n+1) : l.orphan u (n+1) t ↔ l.orphan u n t ∨ ∃ b, t = l.mid b ∧ l.ret b (n+1) := by
  constructor
  · rintro ⟨x,e,v,a,b,c⟩
    rcases b.eq_or_lt with q|q
    · exact .inr ⟨x,e,q ▸ a⟩
    · exact .inl ⟨x,e,v,a,by omega,c⟩
  · rintro (⟨x,e,v,a,b,c⟩|⟨x,e,a⟩)
    · exact ⟨x,e,v,a,by omega,c⟩
    · exact ⟨x,e,_,a,le_rfl,by omega⟩

theorem gave_next (s : 2*H ≤ n) (k : n < N) :
    l.gave (n+1) i ↔ (l.keepL n i ∧ ¬l.died (n+1) i ∧ ¬l.died (n+1) (i+1)) ∨
      (l.kidL (n+1) (i+1) ∧ ¬l.orphan (n+1) (n+1) (i-1)) := by
  have po := l.pos; have wi := l.wide
  constructor
  · rintro ⟨u,w,b,su,x,o,o',r⟩
    rcases x.eq_or_lt with e|e
    · exact .inr ⟨⟨w,e ▸ b⟩,e ▸ r⟩
    rw [orphan_next (by omega),not_or] at r
    refine .inl ⟨⟨⟨u,w,b,su,by omega,fun v p q => o v p (by omega),fun v p q => o' v p (by omega),r.1⟩,r.2⟩,
      fun d => died_off d (o _ (by omega) le_rfl),fun d => ?_⟩
    rcases le_or_gt w (n+1) with q|q
    · exact died_off d (o' _ q le_rfl)
    · exact births_off b.1 (by omega) (by omega) (died_on d)
  · rintro (⟨⟨⟨u,w,b,su,x,o,o',r⟩,r'⟩,d,d'⟩|⟨⟨w,b⟩,r⟩)
    · refine ⟨u,w,b,su,by omega,fun v p q => ?_,fun v p q => ?_,by rw [orphan_next (by omega),not_or]; exact ⟨r,r'⟩⟩
      · rcases q.eq_or_lt with e|e
        · rw [e]; exact by_contra fun g => d (lost s k (o n x le_rfl) g)
        · exact o v p (by omega)
      · rcases q.eq_or_lt with e|e
        · subst e
          rcases p.eq_or_lt with f|f
          · exact f ▸ b.1.2.2
          · exact by_contra fun g => d' (lost s k (o' n (by omega) le_rfl) g)
        · exact o' v p (by omega)
    · have := l.long b.1.1
      refine ⟨n+1,w,b,by omega,le_rfl,fun v p q => ?_,fun v p q => by omega,r⟩
      have := (donor_right b (show n+1 ≤ v+H by omega) (by omega) (by omega)).1
      rwa [show i+1-1 = i by ring] at this

theorem flip_keepL : l.flip.keepL n i ↔ l.keepR n (Q-2-i) := by
  have e : ∀ b, i-1 = Q-1-l.mid b ↔ Q-2-i+2 = l.mid b := fun b => by omega
  simp only [keepL,keepR,flip_gave]
  simp only [flip,e]

theorem took_next (s : 2*H ≤ n) (k : n < N) :
    l.took (n+1) i ↔ (l.keepR n i ∧ ¬l.died (n+1) i ∧ ¬l.died (n+1) (i+1)) ∨
      (l.kidR (n+1) i ∧ ¬l.orphan (n+1) (n+1) (i+2)) := by
  have := gave_next (l := l.flip) (i := Q-2-i) s k
  simp only [flip_gave,flip_keepL,flip_orphan,flip_died,kidL,flip_fromLeft,show Q-2-(Q-2-i) = i by ring,show Q-1-(Q-2-i) = i+1 by ring,
    show Q-1-(Q-2-i+1) = i by ring,show Q-1-(Q-2-i-1) = i+2 by ring] at this
  rw [this]
  simp only [kidR,and_comm (a := ¬l.died (n+1) (i+1))]

end
end Gacs.Paper.SteadyBirth.Erosion.Life
