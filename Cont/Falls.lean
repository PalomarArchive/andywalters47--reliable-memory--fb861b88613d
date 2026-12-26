module

public import Cont.Moves

/-! Deaths, late contacts, reads and births in the shown row. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Erosion.Life
open scoped Classical
noncomputable section

variable {Q : ℤ} {G L H M D N : ℕ} {l : Life Q G L H M D N} {i : ℤ} {n u w r c : ℕ}

theorem dies_open (d : l.dies i r (n+1)) (t : ¬l.touch r i) : ¬l.link n i := by
  have po := l.pos; have ld := l.long d.1; have sd := l.short d.1
  rintro (⟨_,la⟩|⟨u,w,b,x,y⟩|⟨u,w,b,x,y⟩)
  · exact la ⟨r,n+1,.inl d,by omega,by omega,t⟩
  · have sb := l.short b.1.1
    have := (donor_right b (show u ≤ n+1+H by omega) (by omega) (l.inside d.1).2).1
    rw [show i+1-1 = i by ring] at this
    exact d.2.2 this
  · exact births_off b.1 x y (dies_on d (by omega) (by omega))

theorem dies_open' (d : l.dies (i+1) r (n+1)) (t : ¬l.touch r i) : ¬l.link n i := by
  have := dies_open (l := l.flip) (i := Q-2-i) (n := n) (r := r)
    (by rw [flip_dies,show Q-1-(Q-2-i) = i+1 by ring]; exact d)
    (by change ¬l.touch r (Q-2-(Q-2-i)); rwa [show Q-2-(Q-2-i) = i by ring])
  rwa [flip_link,show Q-2-(Q-2-i) = i by ring] at this

/-- A special site dies by a retirement. -/
def cut (l : Life Q G L H M D N) (m : ℕ) (i : ℤ) : Prop := ∃ b, i = l.mid b ∧ l.ret b m ∧ l.died m i

theorem died_open (d : l.died (n+1) i) (c : ¬l.cut (n+1) i) : (i < Q-1 ∧ ¬l.link n i) ∨ (0 < i ∧ ¬l.link n (i-1)) := by
  have d' := d
  obtain ⟨r,d⟩ := d
  refine ((l.dead d.1 d.2.1 d.2.2).resolve_left fun ⟨b,q⟩ => c ⟨b,q.1,q.2,d'⟩).imp (fun ⟨a,b⟩ => ⟨a,dies_open d b⟩) fun ⟨a,b⟩ => ⟨a,?_⟩
  exact dies_open' (by rwa [show i-1+1 = i by ring]) b

/-- A donor whose rear dies is marked while its child has the higher load. -/
theorem pledge (k : n < N) (d : l.died (n+1) (i-1)) (nc : ¬l.cut (n+1) (i-1)) (g : l.gave n i)
    (p : 0 < l.load n i) (q : l.load n i < l.load n (i+1)) : l.right n i := by
  obtain ⟨u,w,b,su,un,on,on',kept⟩ := g
  have po := l.pos; have wi := l.wide
  have lb := l.long b.1.1; have sb := l.short b.1.1
  have ib := (l.inside b.1.1).2
  have oi := on n un le_rfl
  have far : u+4*H < n+1 := by
    by_contra! f
    have := (donor_right b (show u ≤ n+1+H by omega) f (by omega)).2
    rw [show i+1-2 = i-1 by ring] at this
    rcases this with t|⟨x,e,v,rv,vn,uv⟩
    · exact died_off d (l.tight t).1
    rcases vn.eq_or_lt with q|q
    · exact nc ⟨x,e,q ▸ rv,d⟩
    · exact kept ⟨x,e,v,rv,by omega,uv⟩
  have o := on' n (by omega) le_rfl
  obtain ⟨-,-,e1,-,-,-,-,pr⟩ := b
  rw [show i+1-1 = i by ring,show i+1-2 = i-1 by ring] at pr
  rw [show i+1-1 = i by ring] at e1
  have q' := q.trans_le (load_le o)
  have p' : l.load n i = l.lev n i := by
    by_cases c : ∃ x y, l.call i x y ∧ x ≤ n ∧ n < y ∧ l.on y i
    · obtain ⟨x,y,c,a,b,ow⟩ := c
      obtain ⟨e,f,_⟩ := l.held c a b
      rw [load_over c a b ow] at p ⊢
      rcases l.loads c (e.mp oi) ow with g|g
      · rw [g,f]
      · omega
    · push Not at c
      rw [load_stored fun x y h a b => c x y h a b]
  have f1 (v) (a : u ≤ v) (b : v ≤ n) : l.lev v i = l.lev n i :=
    ((fall (l := l) (by omega) (by omega) b fun x p q => on x (by omega) q).2 (by omega)).symm
  have f2 (v) (a : w ≤ v) (b : v ≤ n) : l.lev v (i+1) = l.lev n (i+1) :=
    ((fall (l := l) (by omega) (by omega) b fun x p q => on' x (by omega) q).2 (by omega)).symm
  have high (v) (a : w ≤ v) (b : v ≤ n) : l.lev v i < l.lev v (i+1) := by
    rw [f1 v (by omega) b,f2 v a b]; omega
  have iQ : i < Q-1 := by have := l.last o; omega
  have mk : ∀ v, w+2*H ≤ v → v ≤ n → l.mark v i := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base =>
      refine fun _ => (pr (by rw [f1 u le_rfl un]; omega) (by omega)).resolve_right ?_
      rintro ⟨z,e,x,rx,xw,ux⟩
      exact kept ⟨z,e,x,rx,by omega,ux⟩
    | succ v hv ih =>
      intro vn
      have ih := ih (by omega)
      by_cases c : ∃ x, l.call i x (v+1)
      · obtain ⟨x,c⟩ := c
        have lc := l.long c; have sc := l.short c
        obtain ⟨e,_,f⟩ := l.held c (show x ≤ v by omega) (by omega)
        by_contra no
        have := ((l.clean c (e.mp (on v (by omega) (by omega))) (on _ (by omega) vn) (f.mp ih) no).1 iQ).2
        have := high x (by omega) (by omega)
        omega
      · exact (l.change (by omega) (by omega) c).2.2.mpr ih
  refine ⟨oi,.inl ⟨mk n (by omega) le_rfl,?_⟩⟩
  rintro ⟨x,y,cl,a,b⟩
  have sc := l.short cl.1
  have := ((l.clean cl.1 cl.2.1 cl.2.2.1 cl.2.2.2.1 cl.2.2.2.2).1 iQ).2
  have := high x (by omega) a
  omega

/-- A late contact with a lost partner leaves no pending release, and a clean read shows its end. -/
theorem drop_facts (s : 4*H ≤ n) (k : n < N) (h : l.dropR n i) :
    l.hit (n+1) i ∧ l.load n (i+1) ≤ l.load n i ∧ i < Q-1 := by
  obtain ⟨o1,⟨u,w,r,c,cl,di,ru,un,nc,t⟩,r',di'⟩ := h
  have po := l.pos
  have ld := l.long di'.1; have sd := l.short di.1; have lc := l.long cl.1; have sc := l.short cl.1
  obtain ⟨rfl,rfl⟩ := uniq di.1 (show r ≤ n by omega) nc di'.1 (by omega) (by omega)
  have iQ : i < Q-1 := by have := l.last di.2.1; omega
  obtain ⟨tu,le⟩ := (l.clean cl.1 cl.2.1 cl.2.2.1 cl.2.2.2.1 cl.2.2.2.2).1 iQ
  have on : ∀ v, u ≤ v → v ≤ n+1 → l.on v i := solid (by omega) (by omega) cl.2.1 o1 (by omega)
  have p1 : l.load n (i+1) = l.lev u (i+1) := by
    have oc := di.2.2
    rw [load_stored fun u' w' h' x' y' => by
      rw [← (uniq di.1 (show r ≤ n by omega) nc h' x' y').2]; exact oc]
    rw [(l.held di.1 (show r ≤ n by omega) nc).2.1,(l.held di.1 ru.le (by omega)).2.1]
  have p2 : ∀ v, u ≤ v → v ≤ n → l.lev v i = l.lev u i := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ v hv ih =>
      intro q
      have ih := ih (by omega)
      by_cases k : ∃ x, l.call i x (v+1)
      · obtain ⟨x,k⟩ := k
        have lg := l.long k
        obtain ⟨e,f,_⟩ := l.held k (show x ≤ v by omega) (by omega)
        rw [no_release (by omega) di t iQ k (e.mp (on v (by omega) (by omega))) (on (v+1) (by omega) (by omega))
          (by omega) (by omega),← f,ih]
      · rw [(l.change (by omega) (by omega) k).2.1,ih]
  refine ⟨⟨o1,r,di,t,?_⟩,?_,iQ⟩
  · rw [show n+1-1 = n by omega]
    exact keeps (by omega) (by omega) un tu (fun v a b => on v a (by omega)) fun v a b => dies_on di (by omega) (by omega)
  rw [p1]
  refine le.trans ?_
  rw [← p2 n un le_rfl]
  by_cases k : ∃ x y, l.call i x y ∧ x ≤ n ∧ n < y ∧ l.on y i
  · obtain ⟨x,y,k,a,b,ow⟩ := k
    obtain ⟨e,f,_⟩ := l.held k a b
    rw [load_over k a b ow,no_release (by omega) di t iQ k (e.mp (on _ (by omega) (by omega))) ow (by omega) (by omega),f]
  · push Not at k
    rw [load_stored fun u w h a b => k u w h a b]

theorem hit_open (h : l.hit (n+1) i) : l.here n i ∧ l.here n (i+1) ∧ ¬l.link n i := by
  obtain ⟨_,r,d,t,t'⟩ := h
  rw [show n+1-1 = n by omega] at t'
  exact ⟨.inl (l.tight t').1,.inl (l.tight t').2,dies_open' d t⟩

/-- What a clearing read sees on the right, unless the partner is already lost. -/
theorem read_right (s : 2*H ≤ n) (k : n < N) (cl : l.clears i (n+1) w) (h : ¬l.hidR (n+1) i) (iQ : i < Q-1) :
    l.link (n+1) i ∧ l.on (n+1) (i+1) ∧ l.load n (i+1) ≤ l.load n i := by
  obtain ⟨t,le⟩ := (l.clean cl.1 cl.2.1 cl.2.2.1 cl.2.2.2.1 cl.2.2.2.2).1 iQ
  have o := (l.tight t).2
  have po := l.pos; have wi := l.wide
  refine ⟨.inl ⟨t,?_⟩,o,?_⟩
  · rintro ⟨r,c,d|d,x,y,z⟩
    · have := (uniq d.1 x y cl.1 le_rfl (by have := l.long cl.1; omega)).2
      exact d.2.2 (this ▸ cl.2.2.1)
    · rcases x.eq_or_lt with e|e
      · exact z (e ▸ t)
      · exact h ⟨n+1,w,r,c,cl,d,e,le_rfl,y,z⟩
  · have := load_read (u := n+1) (by omega) cl.1 cl.2.1
    rw [show n+1-1 = n by omega] at this
    rw [this]
    exact (load_next s k o).trans le

theorem read_left (s : 2*H ≤ n) (k : n < N) (cl : l.clears i (n+1) w) (h : ¬l.hidL (n+1) i) (i0 : 0 < i) :
    l.link (n+1) (i-1) ∧ l.on (n+1) (i-1) ∧ l.load n (i-1) ≤ l.load n i := by
  have := read_right (l := l.flip) (i := Q-1-i) (w := w) s k (by rwa [flip_clears,back']) (by rwa [flip_hidR,back']) (by omega)
  rwa [flip_link,flip_load,flip_load,back',show Q-2-(Q-1-i) = i-1 by ring,show Q-1-(Q-1-i+1) = i-1 by ring,
    show (l.flip.on (n+1) (Q-1-i+1) ↔ l.on (n+1) (i-1)) by change l.on _ (Q-1-(Q-1-i+1)) ↔ _; rw [show Q-1-(Q-1-i+1) = i-1 by ring]] at this

/-- What a releasing read sees on the right. -/
theorem free_right (s : 4*H ≤ n) (k : n < N) (ca : l.call i (n+1) w) (o : l.on (n+1) i) (o' : l.on w i)
    (ne : l.lev w i ≠ l.lev (n+1) i) : ¬l.right (n+1) i ∧
      (i < Q-1 → l.link (n+1) i ∧ l.on (n+1) (i+1) ∧ l.load n (i+1) ≤ l.load n i) := by
  have po := l.pos; have wi := l.wide; have lc := l.long ca; have sc := l.short ca
  obtain ⟨-,nm,rs,-⟩ := (l.loads ca o o').resolve_left ne
  have lost (r c) (d : l.dies (i+1) r c) (x : r ≤ n+1) (y : n+1 < c) (z : ¬l.touch r i) : False := by
    have iQ : i < Q-1 := by have := l.last d.2.1; omega
    have := l.short d.1
    exact ne (no_release (by omega) d z iQ ca o o' y (by omega))
  refine ⟨?_,fun iQ => ?_⟩
  · rintro ⟨_,⟨mk,np⟩|⟨u,w',r,c,cl,d,ru,x,y,z⟩⟩
    · exact np ⟨_,w,⟨ca,o,o',mk,nm⟩,le_rfl,by omega⟩
    · exact lost r c d (by omega) y z
  · obtain ⟨le,t⟩ := rs iQ
    have t := t (n+1) (by omega) le_rfl
    refine ⟨.inl ⟨t,?_⟩,(l.tight t).2,?_⟩
    · rintro ⟨r,c,d|d,x,y,z⟩
      · have := (uniq d.1 x y ca le_rfl (by omega)).2
        exact d.2.2 (this ▸ o')
      · exact lost r c d x y z
    · have := load_read (u := n+1) (by omega) ca o
      rw [show n+1-1 = n by omega] at this
      rw [this]
      exact (load_next (by omega) k (l.tight t).2).trans le

theorem free_left (s : 4*H ≤ n) (k : n < N) (ca : l.call i (n+1) w) (o : l.on (n+1) i) (o' : l.on w i)
    (ne : l.lev w i ≠ l.lev (n+1) i) : ¬l.left (n+1) i ∧
      (0 < i → l.link (n+1) (i-1) ∧ l.on (n+1) (i-1) ∧ l.load n (i-1) ≤ l.load n i) := by
  have := free_right (l := l.flip) (i := Q-1-i) (w := w) s k (by change l.call _ _ _; rwa [back'])
    (by change l.on _ _; rwa [back']) (by change l.on _ _; rwa [back']) (by change l.lev _ _ ≠ l.lev _ _; rwa [back'])
  rw [flip_right,flip_link,flip_load,flip_load,back',show Q-2-(Q-1-i) = i-1 by ring,show Q-1-(Q-1-i+1) = i-1 by ring,
    show (l.flip.on (n+1) (Q-1-i+1) ↔ l.on (n+1) (i-1)) by change l.on _ (Q-1-(Q-1-i+1)) ↔ _; rw [show Q-1-(Q-1-i+1) = i-1 by ring]] at this
  exact ⟨this.1,fun h => this.2 (by omega)⟩

/-- The donor at the read of its child. Its rear is linked, unless it was retired just before. -/
theorem kid_left (s : 3*H ≤ n) (h : l.kidL n i) : l.on n (i-1) ∧ ¬l.right n (i-1) ∧ ¬l.left n (i-1) ∧
    l.load n (i-1) < top ∧ ((l.link n (i-2) ∧ l.on n (i-2)) ∨ l.orphan n n (i-2)) ∧
    l.load n i = l.load n (i-1)+1 ∧ ¬l.on n i ∧ 0 < i ∧ i < Q := by
  obtain ⟨w,b⟩ := h
  have po := l.pos; have wi := l.wide; have lb := l.long b.1.1; have sb := l.short b.1.1
  have ib := (l.inside b.1.1).2
  have live (v) (x : n ≤ v+H) (y : v ≤ n+4*H) (z : v ≤ N) := donor_right b x y z
  have o := (live n (by omega) (by omega) (by omega)).1
  have idle := (l.born b.1.1 b.1.2.1 b.1.2.2).2.1
  have i0 := l.first o
  have iQ := l.last b.1.2.2
  have ld : l.load n (i-1) = l.lev n (i-1) := by
    by_cases c : ∃ x y, l.call (i-1) x y ∧ x ≤ n ∧ n < y ∧ l.on y (i-1)
    · obtain ⟨x,y,c,x1,y1,ow⟩ := c
      obtain ⟨e,f,_⟩ := l.held c x1 y1
      have sc := l.short c
      rw [load_over c x1 y1 ow]
      rcases l.loads c (e.mp o) ow with g|⟨_,_,g,_⟩
      · rw [g,f]
      · have := (l.tight ((g (by omega)).2 x (by omega) le_rfl)).2
        rw [show i-1+1 = i by ring] at this
        exact absurd this (idle x (by omega) x1)
    · push Not at c
      rw [load_stored fun x y h a b => c x y h a b]
  obtain ⟨-,-,e1,sm,nm,-,tt,-⟩ := id b
  have nd1 (r c) (d : l.dies (i-1) r c) (x : r ≤ n) (y : n < c) : False := by
    have := l.short d.1
    exact d.2.2 (live c (by omega) (by omega) (l.inside d.1).2).1
  -- a rear which is about to die was touched at its read
  have nd2 (r c) (d : l.dies (i-2) r c) (x : r ≤ n) (y : n < c) : l.touch r (i-2) := by
    have sd := l.short d.1
    have old (z v) (rv : l.ret z v) (e : i-2 = l.mid z) (vc : v < c) (nv : n ≤ v+2*H) : False := by
      have := l.calm (by omega) rv vc (e ▸ d.1) (e ▸ d.2.1) (e ▸ d.2.2)
      omega
    rcases (live r (by omega) (by omega) (by omega)).2 with t|⟨z,e,v,rv,vn,nv⟩
    · exact t
    · exact (old z v rv e (by omega) nv).elim
  refine ⟨o,?_,?_,by omega,?_,?_,b.1.2.1,by omega,iQ⟩
  · rintro ⟨_,h|⟨u,w',r,c,_,d,ru,x,y,_⟩⟩
    · exact nm h.1
    · rw [show i-1+1 = i by ring] at d
      exact b.1.2.1 (dies_on d (by omega) y)
  · rintro ⟨_,h|⟨u,w',r,c,_,d,ru,x,y,t⟩⟩
    · exact nm h.1
    · rw [show i-1-1 = i-2 by ring] at d t
      exact t (nd2 r c d (by omega) y)
  · refine (live n (by omega) (by omega) (by omega)).2.imp (fun t => ⟨.inl ⟨t,?_⟩,(l.tight t).1⟩) id
    rintro ⟨r,c,d|d,x,y,z⟩
    · exact z (nd2 r c d x y)
    · rw [show i-2+1 = i-1 by ring] at d
      exact nd1 r c d x y
  · rw [load_over b.1.1 le_rfl (by omega) b.1.2.2,ld,e1]

theorem kid_right (s : 3*H ≤ n) (h : l.kidR n i) : l.on n (i+1) ∧ ¬l.right n (i+1) ∧ ¬l.left n (i+1) ∧
    l.load n (i+1) < top ∧ ((l.link n (i+1) ∧ l.on n (i+2)) ∨ l.orphan n n (i+2)) ∧
    l.load n i = l.load n (i+1)+1 ∧ ¬l.on n i ∧ 0 ≤ i ∧ i < Q-1 := by
  have := kid_left (l := l.flip) s (i := Q-1-i) (n := n) (by
    obtain ⟨w,b⟩ := h
    exact ⟨w,by rwa [flip_fromLeft,back']⟩)
  simp only [flip_right,flip_left,flip_load,flip_link,flip_orphan,back',show Q-1-(Q-1-i-1) = i+1 by ring,
    show Q-2-(Q-1-i-2) = i+1 by ring,show Q-1-(Q-1-i-2) = i+2 by ring] at this
  simp only [flip,back',show Q-1-(Q-1-i-1) = i+1 by ring,show Q-1-(Q-1-i-2) = i+2 by ring] at this
  obtain ⟨a,b,c,d,e,g,h,x,y⟩ := this
  exact ⟨a,c,b,d,e,g,h,by omega,by omega⟩

end
end Gacs.Paper.SteadyBirth.Erosion.Life
