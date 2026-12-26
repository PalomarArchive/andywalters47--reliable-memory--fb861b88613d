module

public import Cut22.Life

/-! The two timers of a real cell bound the waiting and the open marked times of the shown row. -/

@[expose] public section

namespace Gacs.Paper.Contested.Erosion.Life
open scoped Classical
noncomputable section

variable {Q : ℤ} {G L H M D N : ℕ} {l : Life Q G L H M D N} {i : ℤ} {n m u w r c a b : ℕ}

/-- A site cannot be lost and back within one upper dwell. -/
theorem solid (s : 2*H ≤ u) (k : r ≤ N) (o : l.on u i) (o' : l.on r i) (d : r ≤ u+H) : ∀ v, u ≤ v → v ≤ r → l.on v i := by
  by_contra! h
  obtain ⟨v,uv,vr,off⟩ := h
  have ex : ∃ x, v < x ∧ x ≤ r ∧ l.on x i ∧ ¬l.on (x-1) i := by
    by_contra! g
    have all : ∀ x, v ≤ x → x ≤ r → ¬l.on x i := by
      intro x hx
      induction x, hx using Nat.le_induction with
      | base => exact fun _ => off
      | succ x hx ih => exact fun q p => ih (by omega) (by simpa using g (x+1) (by omega) q p)
    exact all r vr le_rfl o'
  obtain ⟨x,vx,xr,on,no⟩ := ex
  have call : ∃ y, l.call i y (x-1+1) := by
    by_contra g
    refine no ((l.change (n := x-1) (by omega) (by omega) g).1.mp ?_)
    rwa [show x-1+1 = x by omega]
  rw [show x-1+1 = x by omega] at call
  obtain ⟨y,call⟩ := call
  have lg := l.long call; have := l.pos
  have off' : ¬l.on y i := mt (l.held call (show y ≤ x-1 by omega) (by omega)).1.mpr no
  have idle := (l.born call off' on).2.1
  rcases le_or_gt u y with q|q
  · exact idle u (by omega) q o
  · exact births_off (l := l) ⟨call,off',on⟩ q.le (by omega) o

theorem dead_gone (h : l.dies i r c) : ¬l.here c i := by
  have lg := l.long h.1; have := l.pos
  have on := dies_on h (show r ≤ c-1 by omega) (by omega)
  rintro (o|⟨u,w,b,x,y⟩)
  · exact h.2.2 o
  · rcases x.lt_or_eq with q|rfl
    · exact births_off b (show u ≤ c-1 by omega) (by omega) on
    · exact (l.born b.1 b.2.1 b.2.2).2.1 (u-1) (by have := l.short h.1; omega) (by omega) on

theorem load_next (s : 2*H ≤ n) (k : n < N) (o : l.on (n+1) i) : l.load n i ≤ l.lev (n+1) i := by
  by_cases p : ∃ u w, l.call i u w ∧ u ≤ n ∧ n < w
  · obtain ⟨u,w,h,x,y⟩ := p
    by_cases ow : l.on w i
    · rw [load_over h x y ow]
      rcases (show n+1 ≤ w from y).lt_or_eq with q|q
      · obtain ⟨e,f,_⟩ := l.held h (show u ≤ n+1 by omega) q
        rw [f]
        rcases l.loads h (e.mp o) ow with g|g <;> omega
      · rw [q]
    · have q : n+1 < w := lt_of_le_of_ne y fun e => ow (e ▸ o)
      rw [load_stored fun u' w' h' x' y' => by rw [← (uniq h x y h' x' y').2]; exact ow,
        (l.held h x y).2.1,(l.held h (by omega) q).2.1]
  · push Not at p
    rw [load_stored fun u w h x y => absurd (p u w h x) (by omega),
      (l.change s k fun ⟨u,h⟩ => by have := p u _ h; have := l.long h; have := l.pos; omega).2.1]

theorem load_le (o : l.on n i) : l.load n i ≤ l.lev n i := by
  by_cases p : ∃ u w, l.call i u w ∧ u ≤ n ∧ n < w ∧ l.on w i
  · obtain ⟨u,w,h,x,y,ow⟩ := p
    obtain ⟨e,f,_⟩ := l.held h x y
    rw [load_over h x y ow,f]
    rcases l.loads h (e.mp o) ow with g|g <;> omega
  · push Not at p
    rw [load_stored fun u w h x y => p u w h x y]

/-- At a read nothing is pending from before. -/
theorem load_read (s : 2*H < u) (h : l.call i u w) (o : l.on u i) : l.load (u-1) i = l.lev u i := by
  have iw := (l.inside h).2
  have lg := l.long h; have po := l.pos
  by_cases p : ∃ x y, l.call i x y ∧ x ≤ u-1 ∧ u-1 < y
  · obtain ⟨x,y,k,a,b⟩ := p
    have e : y = u := by
      rcases lt_trichotomy y w with q|q|q
      · have := (l.apart k h q).1; omega
      · subst q; have := l.same h k; omega
      · have := (l.apart h k q).1; omega
    subst e
    exact load_over k a b o
  · push Not at p
    have := l.change (n := u-1) (i := i) (by omega) (by omega) fun ⟨x,k⟩ => by
      have := p x _ k; have := l.long k; omega
    rw [show u-1+1 = u by omega] at this
    rw [load_stored fun x y k a b => absurd (p x y k a) (by omega),this.2.1]

/-- A cell in a late contact with a lost partner loses no load. -/
theorem no_release (s : 3*H ≤ r) (h : l.dies (i+1) r c) (t : ¬l.touch r i) (iQ : i < Q-1) (k : l.call i u w) (o : l.on u i)
    (o' : l.on w i) (uc : u < c) (rw' : r < w) : l.lev w i = l.lev u i := by
  rcases l.loads k o o' with q|⟨_,_,q,_⟩
  · exact q
  exfalso
  have q := (q iQ).2
  have sh := l.short h.1
  have sk := l.short k
  rcases le_or_gt r u with g|g
  · exact t (q r (by omega) g)
  · have tu := q u (by omega) le_rfl
    have ii := (l.inside h.1).2
    refine t (keeps (l.inside k).1 (by have := l.long h.1; omega) g.le tu (fun v a b => (l.held k a (by omega)).1.mpr o) ?_)
    exact solid (by omega) (by have := l.long h.1; omega) (l.tight tu).2 h.2.1 (by omega)

/-- The partner on the right dies after a late contact. -/
def hit (l : Life Q G L H M D N) (m : ℕ) (i : ℤ) : Prop :=
  l.on m i ∧ ∃ r, l.dies (i+1) r m ∧ ¬l.touch r i ∧ l.touch (m-1) i

theorem on_here (s : 2*H < n) (h : l.here n i) (k' : ∀ m, n ≤ m+H → m ≤ n → l.here m i) : l.on n i := by
  rcases h with o|⟨u,w,b,x,y⟩
  · exact o
  exfalso
  have po := l.pos; have lg := l.long b.1; have sh := l.short b.1
  have hu : l.here (u-1) i := k' (u-1) (by omega) (by omega)
  have idle := (l.born b.1 b.2.1 b.2.2).2.1
  rcases hu with o|⟨u',w',b',x',y'⟩
  · exact idle _ (by omega) (by omega) o
  · have on' : l.on w' i := b'.2.2
    rcases lt_trichotomy w' w with q|q|q
    · have e := (l.apart b'.1 b.1 q).1
      have : w' = u := by omega
      exact b.2.1 (this ▸ on')
    · subst q; have := l.same b.1 b'.1; omega
    · have := (l.apart b.1 b'.1 q).1; omega

/-- In a window of dates where i is present, a late contact on the right ends with a hit. -/
theorem late_hit (s : 3*H ≤ m) (t : l.touch m i) (d : l.dies (i+1) r c) (x : r ≤ m) (y : m < c) (g : ¬l.touch r i)
    (o : ∀ v, m ≤ v → v ≤ c → l.on v i) : l.hit c i := by
  have ii := (l.inside d.1).2
  refine ⟨o c y.le le_rfl,r,d,g,keeps (by omega) (by omega) (by omega) t (fun v a b => o v a (by omega)) fun v a b => ?_⟩
  exact dies_on d (by omega) (by omega)

variable (l) in
/-- At a date well inside a waiting time without a bend the cell is not settled. -/
theorem unsettled {A B : ℕ} (s : 3*H ≤ A) (iQ : i < Q-1) (B' : B ≤ N) (all : ∀ n, A ≤ n → n ≤ B → l.here n i ∧
    (¬l.link n i ∨ l.load n i < l.load n (i+1))) (none' : ∀ n, A ≤ n → n < B → l.hit (n+1) i →
      ¬l.load n (i+1) ≤ l.load n i) (lo : A+2*H ≤ m) (hi : m+H ≤ B) (t : l.touch m i) :
    l.lev m i < l.lev m (i+1) := by
  by_contra! le
  have po := l.pos
  have on (v) (a : A+H < v) (b : v ≤ B) : l.on v i := by
    refine on_here (by omega) (all v (by omega) b).1 fun x p q => (all x (by omega) (by omega)).1
  have om := (l.tight t).1
  have om' := (l.tight t).2
  rcases (all m (by omega) (by omega)).2 with g|g
  · have la : l.late m i := by_contra fun q => g (.inl ⟨t,q⟩)
    obtain ⟨r,c,d|d,x,y,z⟩ := la
    · have := l.short d.1
      exact d.2.2 (on c (by omega) (by omega))
    have sh := l.short d.1
    have ht := late_hit (by omega) t d x y z fun v a b => on v (by omega) (by omega)
    have oc := d.2.2
    have cN := (l.inside d.1).2
    refine none' (c-1) (by omega) (by omega) (by rwa [show c-1+1 = c by omega]) ?_
    -- the partner keeps its load up to its end
    have p1 : l.load (c-1) (i+1) = l.lev m (i+1) := by
      rw [load_stored fun u' w' h' x' y' => by
        rw [← (uniq d.1 (show r ≤ c-1 by omega) (by omega) h' x' y').2]; exact oc]
      rw [(l.held d.1 (show r ≤ c-1 by omega) (by omega)).2.1,(l.held d.1 x y).2.1]
    -- and so does the cell
    have p2 : ∀ v, m ≤ v → v ≤ c-1 → l.lev v i = l.lev m i := by
      intro v hv
      induction v, hv using Nat.le_induction with
      | base => exact fun _ => rfl
      | succ v hv ih =>
        intro q
        have ih := ih (by omega)
        by_cases k : ∃ u, l.call i u (v+1)
        · obtain ⟨u,k⟩ := k
          have lg := l.long k
          have sk := l.short k
          obtain ⟨e,f,_⟩ := l.held k (show u ≤ v by omega) (by omega)
          rw [no_release (by omega) d z iQ k (e.mp (on v (by omega) (by omega))) (on (v+1) (by omega) (by omega))
            (by omega) (by omega),← f,ih]
        · rw [(l.change (by omega) (by omega) k).2.1,ih]
    rw [p1]
    refine le.trans ?_
    rw [← p2 (c-1) (by omega) le_rfl]
    by_cases k : ∃ u w, l.call i u w ∧ u ≤ c-1 ∧ c-1 < w ∧ l.on w i
    · obtain ⟨u,w,k,a,b,ow⟩ := k
      obtain ⟨e,f,_⟩ := l.held k a b
      rw [load_over k a b ow,no_release (by omega) d z iQ k (e.mp (on _ (by omega) (by omega))) ow (by omega) (by omega),f]
    · push Not at k
      rw [load_stored fun u w h a b => k u w h a b]
  · have g' := g.trans_le (load_le om')
    by_cases k : ∃ u w, l.call i u w ∧ u ≤ m ∧ m < w ∧ l.on w i
    · obtain ⟨u,w,k,a,b,ow⟩ := k
      obtain ⟨e,f,_⟩ := l.held k a b
      have ou := e.mp om
      rw [load_over k a b ow] at g'
      rcases l.loads k ou ow with q|⟨_,_,q,_⟩
      · omega
      obtain ⟨q1,q2⟩ := q iQ
      have sk := l.short k
      have t1 := q2 (u-1) (by omega) (by omega)
      rcases (all (u-1) (by omega) (by omega)).2 with v|v
      · refine v (.inl ⟨t1,?_⟩)
        rintro ⟨r,c,d,x,y,z⟩
        have : c ≤ r+H := by rcases d with d|d <;> exact l.short d.1
        exact z (q2 r (by omega) (by omega))
      · rw [load_read (by omega) k ou] at v
        have := load_next (l := l) (n := u-1) (i := i+1) (by omega) (by have := (l.inside k).2; omega)
          (by rw [show u-1+1 = u by omega]; exact (l.tight (q2 u (by omega) le_rfl)).2)
        rw [show u-1+1 = u by omega] at this
        omega
    · push Not at k
      rw [load_stored fun u w h a b => k u w h a b] at g'
      omega

variable (l) in
/-- The timers for the shown row, on its right sides. Date n of the row is the real date S+n. -/
theorem clocks {S K : ℕ} (s : 3*H ≤ S) (KN : S+K ≤ N) :
    DateClocks Q (M+4*H) (D+4*H) (fun n => (l.row (S+n)).field)
      (fun n i => l.hit (S+n+1) i ∧ l.load (S+n) (i+1) ≤ l.load (S+n) i) (fun n i => l.hit (S+n+1) i) K := by
  have po := l.pos
  have wi := l.wide
  constructor
  · intro i a b iQ ab bK all none'
    by_contra! g
    have see : ∀ n, S+a ≤ n → n ≤ S+b → l.here n i ∧ ¬l.right n i ∧ (¬l.link n i ∨ l.load n i < l.load n (i+1)) := by
      intro n p q
      obtain ⟨z,hz,um,h⟩ := all (n-S) (by omega) (by omega)
      simp only [show S+(n-S) = n by omega,Field.view,Option.map_eq_some_iff] at hz h
      obtain ⟨z,hz,rfl⟩ := hz
      obtain ⟨o,rfl⟩ := Shape.cell_some hz
      refine ⟨o,of_decide_eq_false um,h.imp id ?_⟩
      rintro ⟨w,⟨w,hw,rfl⟩,lt⟩
      obtain ⟨_,rfl⟩ := Shape.cell_some hw
      exact lt
    have nob : ∀ n, S+a ≤ n → n < S+b → l.hit (n+1) i → ¬l.load n (i+1) ≤ l.load n i := by
      intro n p q h y
      have := none' (n-S) (by omega) (by omega)
      rw [show S+(n-S) = n by omega] at this
      exact this ⟨h,y⟩
    have un (m) (lo : S+a+2*H ≤ m) (hi : m+H ≤ S+b) (t : l.touch m i) := l.unsettled (by omega) iQ (by omega)
      (fun n p q => ⟨(see n p q).1,(see n p q).2.2⟩) nob lo hi t
    have on (v) (x : S+a+H < v) (y : v ≤ S+b) : l.on v i :=
      on_here (by omega) (see v (by omega) y).1 fun x p q => (see x (by omega) (by omega)).1
    have := l.waits (i := i) (a := S+a+3*H) (b := S+b-H) (by omega) (by omega) (by omega) fun n p q => by
      have o := on n (by omega) (by omega)
      refine ⟨o,fun mk => (see n (by omega) (by omega)).2.1 ⟨o,.inl ⟨mk,?_⟩⟩,fun c => ?_⟩
      · rintro ⟨u,w,cl,x,y⟩
        have sh := l.short cl.1
        obtain ⟨t,le⟩ := (l.clean cl.1 cl.2.1 cl.2.2.1 cl.2.2.2.1 cl.2.2.2.2).1 iQ
        have := un u (by omega) (by omega) t
        omega
      · obtain ⟨t,le⟩ := c.1 iQ
        have := un n (by omega) (by omega) t
        omega
    omega
  · intro i a b iQ ab bK all none'
    by_contra! g
    have see : ∀ n, S+a ≤ n → n ≤ S+b → l.right n i ∧ ¬l.link n i := by
      intro n p q
      obtain ⟨z,hz,um,h⟩ := all (n-S) (by omega) (by omega)
      simp only [show S+(n-S) = n by omega,Field.view,Option.map_eq_some_iff] at hz h
      obtain ⟨z,hz,rfl⟩ := hz
      obtain ⟨o,rfl⟩ := Shape.cell_some hz
      exact ⟨of_decide_eq_true um,h⟩
    have nob : ∀ n, S+a < n → n ≤ S+b → ¬l.hit n i := by
      intro n p q h
      have := none' (n-1-S) (by omega) (by omega)
      rw [show S+(n-1-S)+1 = n by omega] at this
      exact this h
    have on (v) (x : S+a ≤ v) (y : v ≤ S+b) : l.on v i := (see v x y).1.1
    have := l.falls (i := i) (a := S+a+3*H) (b := S+b-H) (by omega) (by omega) (by omega) fun n p q => by
      refine ⟨on n (by omega) (by omega),?_,.inl ⟨iQ,fun t => (see n (by omega) (by omega)).2 (.inl ⟨t,?_⟩)⟩⟩
      · rcases (see n (by omega) (by omega)).1.2 with h|⟨u,w,r,c,cl,d,ru,un,nc,z⟩
        · exact h.1
        have sh := l.short d.1
        exact absurd (late_hit (m := u) (by omega) ((l.clean cl.1 cl.2.1 cl.2.2.1 cl.2.2.2.1 cl.2.2.2.2).1 iQ).1 d ru.le
          (by omega) z fun v a b => on v (by omega) (by omega)) (nob c (by omega) (by omega))
      · rintro ⟨r,c,d|d,x,y,z⟩
        · have := l.short d.1
          exact d.2.2 (on c (by omega) (by omega))
        have sh := l.short d.1
        exact nob c (by omega) (by omega) (late_hit (by omega) t d x y z fun v a b => on v (by omega) (by omega))
    omega

end
end Gacs.Paper.Contested.Erosion.Life
