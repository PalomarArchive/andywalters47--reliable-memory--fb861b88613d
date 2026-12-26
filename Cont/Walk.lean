module

public import Cont.Falls

/-! From one date to the next the shown row makes a finite sequence of good events: marks, deaths, contacts, reads and
births, each kind in the order of the sites. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Erosion.Life
open scoped Classical
noncomputable section
set_option linter.unusedSimpArgs false

variable {Q : ℤ} {G L H M D N : ℕ} (l : Life Q G L H M D N) (n : ℕ)

/-- Marks on the right sides of the sites before k. -/
def rowA (k : ℤ) : Shape := {l.row n with right := fun i => l.right n i ∨ (l.fresh n i ∧ i < k)}
def rowB (k : ℤ) : Shape := {l.row n with right := fun i => l.right n i ∨ l.fresh n i,
                                          left := fun i => l.left n i ∨ (l.fresh n i ∧ i < k)}
/-- Deaths before k. -/
def rowC (k : ℤ) : Shape where
  on i := l.here n i ∧ ¬(l.died (n+1) i ∧ i < k)
  lev := l.load n
  right i := (l.right n i ∨ l.fresh n i) ∧ ¬(l.dropR n i ∧ i+1 < k)
  left i := (l.left n i ∨ l.fresh n i) ∧ ¬(l.dropL n i ∧ i-1 < k)
  link i := l.link n i ∧ ¬(l.died (n+1) i ∧ i < k) ∧ ¬(l.died (n+1) (i+1) ∧ i+1 < k)
  gave i := l.keepL n i ∧ ¬(l.died (n+1) i ∧ i < k) ∧ ¬(l.died (n+1) (i+1) ∧ i+1 < k)
  took i := l.keepR n i ∧ ¬(l.died (n+1) i ∧ i < k) ∧ ¬(l.died (n+1) (i+1) ∧ i+1 < k)

def two (x : ℕ → ℤ → Prop) (i : ℤ) : Prop := x n i ∧ ¬l.died (n+1) i ∧ ¬l.died (n+1) (i+1)
def live (i : ℤ) : Prop := l.here n i ∧ ¬l.died (n+1) i
def link3 (i : ℤ) : Prop := l.link (n+1) i ∧ l.live n i ∧ l.live n (i+1)
def right2 (i : ℤ) : Prop := (l.right n i ∨ l.fresh n i) ∧ ¬l.dropR n i
def left2 (i : ℤ) : Prop := (l.left n i ∨ l.fresh n i) ∧ ¬l.dropL n i

/-- Contacts before k. -/
def rowE (k : ℤ) : Shape where
  on := l.live n
  lev := l.load n
  right := l.right2 n
  left := l.left2 n
  link i := l.two n l.link i ∨ (l.link3 n i ∧ i < k)
  gave := l.two n l.keepL
  took := l.two n l.keepR

/-- Reads before k. -/
def rowI (k : ℤ) : Shape where
  on := l.live n
  lev i := if i < k then l.load (n+1) i else l.load n i
  right i := if i < k then l.right (n+1) i else l.right2 n i
  left i := if i < k then l.left (n+1) i else l.left2 n i
  link := l.link3 n
  gave := l.two n l.keepL
  took := l.two n l.keepR

/-- Births before k. -/
def rowJ (k : ℤ) : Shape where
  on i := l.live n i ∨ (l.kid (n+1) i ∧ i < k)
  lev := l.load (n+1)
  right := l.right (n+1)
  left := l.left (n+1)
  link i := l.link3 n i ∨ (l.kidL (n+1) (i+1) ∧ i+1 < k) ∨ (l.kidR (n+1) i ∧ i < k)
  gave i := l.two n l.keepL i ∨ ((l.kidL (n+1) (i+1) ∧ ¬l.orphan (n+1) (n+1) (i-1)) ∧ i+1 < k)
  took i := l.two n l.keepR i ∨ ((l.kidR (n+1) i ∧ ¬l.orphan (n+1) (n+1) (i+2)) ∧ i < k)

variable {l n} {i : ℤ}

theorem gave_here (h : l.gave n i) : l.here n i ∧ l.here n (i+1) := by
  obtain ⟨u,w,b,_,un,o,o',_⟩ := h
  refine ⟨.inl (o n un le_rfl),?_⟩
  rcases le_or_gt w n with q|q
  · exact .inl (o' n q le_rfl)
  · exact .inr ⟨u,w,b.1,un,q⟩

theorem took_here (h : l.took n i) : l.here n i ∧ l.here n (i+1) := by
  obtain ⟨u,w,b,_,un,o,o',_⟩ := h
  refine ⟨?_,.inl (o n un le_rfl)⟩
  rcases le_or_gt w n with q|q
  · exact .inl (o' n q le_rfl)
  · exact .inr ⟨u,w,b.1,un,q⟩

theorem row_fine (h : n ≤ N) : (l.row n).Fine Q :=
  ⟨fun _ h => (here_range h).1,fun _ h => (here_range h).2,fun _ q => link_here h q,fun _ h => load_top h,
    fun _ h => h.elim gave_here took_here⟩

theorem fineA (h : n ≤ N) (k : ℤ) : (l.rowA n k).Fine Q := by
  obtain ⟨a,b,c,d,e⟩ := row_fine (l := l) h
  exact ⟨a,b,c,d,e⟩
theorem fineB (h : n ≤ N) (k : ℤ) : (l.rowB n k).Fine Q := by
  obtain ⟨a,b,c,d,e⟩ := row_fine (l := l) h
  exact ⟨a,b,c,d,e⟩
theorem fineC (h : n ≤ N) (k : ℤ) : (l.rowC n k).Fine Q := by
  obtain ⟨a,b,c,d,e⟩ := row_fine (l := l) h
  refine ⟨fun i q => a i q.1,fun i q => b i q.1,fun i q => ⟨⟨(c i q.1).1,q.2.1⟩,⟨(c i q.1).2,q.2.2⟩⟩,fun i q => d i q.1,fun i q => ?_⟩
  have o := e i (q.imp (fun q => q.1.1) fun q => q.1.1)
  have r := q.elim And.right And.right
  exact ⟨⟨o.1,r.1⟩,⟨o.2,r.2⟩⟩
theorem two_live (h : n ≤ N) (q : l.two n l.keepL i ∨ l.two n l.keepR i) : l.live n i ∧ l.live n (i+1) := by
  have o := (row_fine (l := l) h).given i (q.imp (fun q => q.1.1) fun q => q.1.1)
  have r := q.elim And.right And.right
  exact ⟨⟨o.1,r.1⟩,⟨o.2,r.2⟩⟩
theorem fineE (h : n ≤ N) (k : ℤ) : (l.rowE n k).Fine Q := by
  obtain ⟨a,b,c,d,e⟩ := row_fine (l := l) h
  exact ⟨fun i q => a i q.1,fun i q => b i q.1,
    fun i q => q.elim (fun q => ⟨⟨(c i q.1).1,q.2.1⟩,⟨(c i q.1).2,q.2.2⟩⟩) fun q => q.1.2,fun i q => d i q.1,
    fun i q => two_live h q⟩
theorem live_next (s : 2*H ≤ n) (k : n < N) (h : l.live n i) : l.here (n+1) i := (here_next s k).mpr (.inl h)
theorem fineI (s : 2*H ≤ n) (h : n < N) (k : ℤ) : (l.rowI n k).Fine Q := by
  refine ⟨fun i q => (here_range q.1).1,fun i q => (here_range q.1).2,fun i q => q.2,fun i q => ?_,fun i q => two_live h.le q⟩
  change (if i < k then _ else _) ≤ _
  split
  · exact load_top (live_next s h q)
  · exact load_top q.1

theorem kid_here (h : l.kid n i) : l.here n i := by
  obtain ⟨w,b⟩ := h
  have := l.long b.1; have := l.pos
  exact .inr ⟨n,w,b,le_rfl,by omega⟩

theorem kid_off (h : l.kid (n+1) i) : ¬l.live n i := fun q => kid_new h q.1

theorem real_live (s : 2*H ≤ n) (k : n < N) (o : l.on (n+1) i) : l.live n i := by
  rcases (here_next s k).mp (.inl o) with h|⟨w,b⟩
  · exact h
  · exact absurd o b.2.1

theorem fineJ (s : 3*H ≤ n) (h : n < N) (k : ℤ) : (l.rowJ n k).Fine Q := by
  have on (i) (q : (l.rowJ n k).on i) : l.here (n+1) i := q.elim (live_next (by omega) h) fun q => kid_here q.1
  have lk (i) (q : l.kidL (n+1) (i+1) ∧ i+1 < k) : (l.rowJ n k).on i ∧ (l.rowJ n k).on (i+1) := by
    have := (kid_left (by omega) q.1).1
    rw [show i+1-1 = i by ring] at this
    exact ⟨.inl (real_live (by omega) h this),.inr ⟨kid_iff.mpr (.inl q.1),q.2⟩⟩
  have rk (i) (q : l.kidR (n+1) i ∧ i < k) : (l.rowJ n k).on i ∧ (l.rowJ n k).on (i+1) :=
    ⟨.inr ⟨kid_iff.mpr (.inr q.1),q.2⟩,.inl (real_live (by omega) h (kid_right (by omega) q.1).1)⟩
  refine ⟨fun i q => (here_range (on i q)).1,fun i q => (here_range (on i q)).2,fun i q => ?_,fun i q => load_top (on i q),fun i q => ?_⟩
  · rcases q with q|q|q
    · exact ⟨.inl q.2.1,.inl q.2.2⟩
    · exact lk i q
    · exact rk i q
  · rcases q with (q|q)|(q|q)
    · exact (two_live h.le (.inl q)).imp .inl .inl
    · exact lk i ⟨q.1.1,q.2⟩
    · exact (two_live h.le (.inr q)).imp .inl .inl
    · exact rk i ⟨q.1.1,q.2⟩

/-- Nothing visible happens. -/
theorem via_idle {a b : Shape} (fa : a.Fine Q) (fb : b.Fine Q) (h : ∀ i, Same a b i) (t : Tied a b) : Via Q a.field b.field ∅ 0 :=
  (Via.act fa fb (e := still) (fun q => q) (act_idle h t)).mono (Set.empty_subset _) le_rfl

theorem via_one {a b : Shape} (fa : a.Fine Q) (fb : b.Fine Q) (h : Act Q a.field b.field still.1 still.2.1) :
    Via Q a.field b.field ∅ 0 := (Via.act fa fb (e := still) (fun q => q) h).mono (Set.empty_subset _) le_rfl

theorem below {k j : ℤ} (h : j ≠ k) : j < k+1 ↔ j < k := by omega

theorem stepA (h : n ≤ N) (k : ℤ) : Via Q (l.rowA n k).field (l.rowA n (k+1)).field ∅ 0 := by
  have other (j) (q : j ≠ k) : Same (l.rowA n k) (l.rowA n (k+1)) j := by simp [Same,rowA,below q]
  by_cases f : l.fresh n k ∧ ¬l.right n k
  · exact via_one (fineA h _) (fineA h _) (act_right (i := k) other ⟨rfl,rfl,rfl⟩ (.inl f.1.1) (.inl f.1.1) rfl (.inr ⟨f.1,by omega⟩) .rfl)
  · refine via_idle (fineA h _) (fineA h _) (fun j => ?_) ⟨rfl,rfl,rfl⟩
    by_cases q : j = k
    · subst q
      simp only [Same,rowA,row,true_and,and_true,lt_irrefl,and_false,or_false,lt_add_one,iff_self]
      intro _; tauto
    · exact other j q

theorem stepB (h : n ≤ N) (k : ℤ) : Via Q (l.rowB n k).field (l.rowB n (k+1)).field ∅ 0 := by
  have other (j) (q : j ≠ k) : Same (l.rowB n k) (l.rowB n (k+1)) j := by simp [Same,rowB,below q]
  by_cases f : l.fresh n k ∧ ¬l.left n k
  · exact via_one (fineB h _) (fineB h _) (act_left (i := k) other ⟨rfl,rfl,rfl⟩ (.inl f.1.1) (.inl f.1.1) rfl .rfl (.inr ⟨f.1,by omega⟩))
  · refine via_idle (fineB h _) (fineB h _) (fun j => ?_) ⟨rfl,rfl,rfl⟩
    by_cases q : j = k
    · subst q
      simp only [Same,rowB,row,true_and,and_true,lt_irrefl,and_false,or_false,lt_add_one,iff_self]
      intro _; tauto
    · exact other j q

/-- The label of a death at site k. -/
def bell (l : Life Q G L H M D N) (n : ℕ) (k : ℤ) : Label :=
  (fun j => j = k-1 ∧ l.hit (n+1) j,fun j => j = k+1 ∧ l.flip.hit (n+1) (Q-1-j),l.cut (n+1) k)

theorem flip_cut : l.flip.cut n i ↔ l.cut n (Q-1-i) := by
  have : ∀ b, i = Q-1-l.mid b ↔ Q-1-i = l.mid b := fun b => by omega
  simp only [cut,flip_died]
  simp only [flip,this]

/-- The row is not complete. -/
def Torn (l : Life Q G L H M D N) (n : ℕ) : Prop := ¬∀ i, 0 ≤ i → i < Q-1 → l.link n i

theorem hit_left (h : l.flip.hit (n+1) (Q-1-i)) : l.here n i ∧ l.here n (i-1) ∧ ¬l.link n (i-1) ∧ l.on (n+1) i := by
  obtain ⟨a,b,c⟩ := hit_open h
  rw [flip_here,back'] at a
  rw [flip_here,show Q-1-(Q-1-i+1) = i-1 by ring] at b
  rw [flip_link,show Q-2-(Q-1-i) = i-1 by ring] at c
  have := h.1
  change l.on _ (Q-1-(Q-1-i)) at this
  rw [back'] at this
  exact ⟨a,b,c,this⟩

theorem drop_left (s : 4*H ≤ n) (k : n < N) (h : l.dropL n i) :
    l.flip.hit (n+1) (Q-1-i) ∧ l.load n (i-1) ≤ l.load n i ∧ 0 < i := by
  have := drop_facts (l := l.flip) (i := Q-1-i) s k (by rwa [flip_dropR,back'])
  rw [flip_load,flip_load,back',show Q-1-(Q-1-i+1) = i-1 by ring] at this
  exact ⟨this.1,this.2.1,by omega⟩

theorem pledge_left (k : n < N) (d : l.died (n+1) (i+1)) (nc : ¬l.cut (n+1) (i+1)) (g : l.took n (i-1))
    (p : 0 < l.load n i) (q : l.load n i < l.load n (i-1)) : l.left n i := by
  have := pledge (l := l.flip) (i := Q-1-i) k (by rwa [flip_died,show Q-1-(Q-1-i-1) = i+1 by ring])
    (by rwa [flip_cut,show Q-1-(Q-1-i-1) = i+1 by ring])
    (by rwa [flip_gave,show Q-2-(Q-1-i) = i-1 by ring])
    (by rwa [flip_load,back']) (by rwa [flip_load,flip_load,back',show Q-1-(Q-1-i+1) = i-1 by ring])
  rwa [flip_right,back'] at this

theorem prune {p q : Prop} {j k : ℤ} (d : l.died (n+1) k) (h : p ↔ q) :
    (p ∧ ¬(l.died (n+1) j ∧ j < k+1) ∧ ¬(l.died (n+1) (j+1) ∧ j+1 < k+1)) ↔
      (q ∧ ¬(l.died (n+1) j ∧ j < k) ∧ ¬(l.died (n+1) (j+1) ∧ j+1 < k)) ∧ j ≠ k ∧ j ≠ k-1 := by
  rw [h]
  by_cases a : j = k
  · subst a; simp [d]
  by_cases b : j = k-1
  · subst b; simp [d]
  rw [below a,below (show j+1 ≠ k by omega)]
  tauto

theorem prune' {p : Prop} {j k : ℤ} (d : ¬l.died (n+1) k) :
    (p ∧ ¬(l.died (n+1) j ∧ j < k+1) ∧ ¬(l.died (n+1) (j+1) ∧ j+1 < k+1)) ↔
      (p ∧ ¬(l.died (n+1) j ∧ j < k) ∧ ¬(l.died (n+1) (j+1) ∧ j+1 < k)) := by
  by_cases a : j = k
  · subst a; simp [d]
  by_cases b : j+1 = k
  · subst b; simp only [d,below a,false_and,not_false_eq_true,and_true]
  rw [below a,below b]

theorem stepC (s : 4*H ≤ n) (h : n < N) (tn : l.Torn n) (k : ℤ) :
    Via Q (l.rowC n k).field (l.rowC n (k+1)).field {z | l.died (n+1) k ∧ z = ((l.rowC n k).field,bell l n k)}
      ((if k = l.mid true ∧ l.ret true (n+1) then 1 else 0)+(if k = l.mid false ∧ l.ret false (n+1) then 1 else 0)) := by
  have fk (k) := fineC (l := l) h.le k
  by_cases d : l.died (n+1) k
  swap
  · refine (via_idle (fk _) (fk _) (fun j => ?_) ⟨?_,?_,?_⟩).mono (fun z q => absurd q.1 d) (Nat.zero_le _)
    · by_cases a : j = k
      · subst a; simp only [Same,rowC,d,below (show j+1 ≠ j by omega),below (show j-1 ≠ j by omega),false_and,not_false_eq_true,and_true,true_and,and_self,iff_self,implies_true]
      by_cases b : j+1 = k
      · subst b
        have : ¬l.dropR n j := fun q => d q.2.2
        simp only [Same,rowC,this,below a,below (show j-1 ≠ j+1 by omega),false_and,not_false_eq_true,and_true,true_and,and_self,iff_self,implies_true]
      by_cases c : j-1 = k
      · subst c
        have : ¬l.dropL n j := fun q => d q.2.2
        simp only [Same,rowC,this,below a,below b,false_and,not_false_eq_true,and_true,true_and,and_self,iff_self,implies_true]
      simp only [Same,rowC,below a,below b,below c,false_and,not_false_eq_true,and_true,true_and,and_self,iff_self,implies_true]
    · exact funext fun j => propext (prune' d)
    · exact funext fun j => propext (prune' d)
    · exact funext fun j => propext (prune' d)
  have ok := died_on d
  have same (x : ℤ) (a : x ≠ k) : (l.rowC n k).on x ↔ (l.rowC n (k+1)).on x := by simp only [rowC,below a,false_and,not_false_eq_true,and_true,true_and,and_self,iff_self,implies_true]
  have alive (x : ℤ) (a : l.here n x) (b : l.on (n+1) x) (t : ℤ) : (l.rowC n t).on x := ⟨a,fun q => died_off q.1 b⟩
  by_cases nc : l.cut (n+1) k
  · refine (Via.odd (e := bell l n k) (fk k) (fk (k+1)) nc (cut_odd (k := k) (fk k).neat.1 (fk (k+1)).neat.1
      (Shape.on_iff.mpr ⟨.inl ok,by simp⟩) (Shape.cell_none.mpr fun q => q.2 ⟨d,by omega⟩)
      (fun x a => by rw [Shape.on_iff,Shape.on_iff]; exact (same x a).symm) (fun j => prune d .rfl))
      (fun f => tn fun i a b => (f i a b).1) fun f => Shape.cell_none.mp (f k) ⟨.inl ok,by simp⟩).mono ?_ ?_
    · rintro z ⟨_,rfl⟩; rfl
    · obtain ⟨x,e,r,-⟩ := nc
      cases x
      · rw [ite_eq_left (show k = l.mid false ∧ l.ret false (n+1) from ⟨e,r⟩)]; omega
      · rw [ite_eq_left (show k = l.mid true ∧ l.ret true (n+1) from ⟨e,r⟩)]; omega
  refine (Via.act (e := bell l n k) (fk k) (fk (k+1)) nc (act_die (i := k) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)).mono ?_ (Nat.zero_le _)
  · rintro j ⟨rfl,q⟩
    obtain ⟨a,b,c⟩ := hit_open q
    exact ⟨rfl,alive _ a q.1 _,fun g => c g.1⟩
  · rintro j ⟨rfl,q⟩
    obtain ⟨a,b,c,e⟩ := hit_left q
    rw [show k+1-1 = k by ring] at c
    exact ⟨rfl,alive _ a e _,fun g => c g.1⟩
  · exact ⟨.inl ok,by simp⟩
  · exact (died_open d nc).imp (fun q => ⟨q.1,fun g => q.2 g.1⟩) fun q => ⟨q.1,fun g => q.2 g.1⟩
  · intro _ _ g p q
    refine ⟨.inl (pledge h (by rwa [show k+1-1 = k by ring]) (by rwa [show k+1-1 = k by ring]) g.1.1 p (by rwa [show k+1+1 = k+2 by ring])),?_⟩
    rintro ⟨_,q⟩; omega
  · intro _ e g p q
    refine ⟨.inl (pledge_left h (by rwa [show k-1+1 = k by ring]) (by rwa [show k-1+1 = k by ring]) (by rw [show k-1-1 = k-2 by ring]; exact g.1.1) p
      (by rwa [show k-1-1 = k-2 by ring])),?_⟩
    rintro ⟨q,_⟩
    have := q.2.2
    rw [show k-1-1 = k-2 by ring] at this
    exact e.2.1 ⟨this,by omega⟩
  · exact fun q => q.2 ⟨d,by omega⟩
  · intro j a b c
    simp only [Same,rowC,below a,below (show j+1 ≠ k by omega),below (show j-1 ≠ k by omega),false_and,not_false_eq_true,and_true,true_and,and_self,iff_self,implies_true]
  · by_cases q : l.dropR n (k-1)
    · obtain ⟨a,b,_⟩ := drop_facts s h q
      rw [show k-1+1 = k by ring] at b
      refine .inr ⟨⟨rfl,a⟩,alive _ (hit_open a).1 a.1 _,alive _ (hit_open a).1 a.1 _,b,rfl,fun g => g.2 ⟨q,by omega⟩,?_⟩
      simp only [rowC,below (show k-1-1 ≠ k by omega),false_and,not_false_eq_true,and_true,true_and,and_self,iff_self,implies_true]
    · refine .inl ?_
      simp only [Same,rowC,q,below (show k-1 ≠ k by omega),below (show k-1-1 ≠ k by omega),false_and,not_false_eq_true,and_true,true_and,and_self,iff_self,implies_true]
  · by_cases q : l.dropL n (k+1)
    · obtain ⟨a,b,_⟩ := drop_left s h q
      rw [show k+1-1 = k by ring] at b
      obtain ⟨x,_,_,y⟩ := hit_left a
      refine .inr ⟨⟨rfl,a⟩,alive _ x y _,alive _ x y _,b,rfl,fun g => g.2 ⟨q,by omega⟩,?_⟩
      simp only [rowC,below (show k+1+1 ≠ k by omega),false_and,not_false_eq_true,and_true,true_and,and_self,iff_self,implies_true]
    · refine .inl ?_
      simp only [Same,rowC,q,below (show k+1 ≠ k by omega),below (show k+1+1 ≠ k by omega),false_and,not_false_eq_true,and_true,true_and,and_self,iff_self,implies_true]
  · exact fun j => prune d .rfl
  · exact fun j => prune d .rfl
  · exact fun j => prune d .rfl
  · rintro z ⟨_,rfl⟩; rfl

theorem stepE (h : n ≤ N) (k : ℤ) : Via Q (l.rowE n k).field (l.rowE n (k+1)).field ∅ 0 := by
  by_cases q : l.link3 n k ∧ ¬l.two n l.link k
  · refine via_one (fineE h _) (fineE h _) (act_join (i := k) (fun j => by simp [Same,rowE]) q.1.2.1 q.1.2.2 (fun j => ?_) rfl rfl)
    by_cases a : j = k
    · subst a; simp [rowE,q.1]
    · simp [rowE,below a,a]
  · refine via_idle (fineE h _) (fineE h _) (fun j => by simp [Same,rowE]) ⟨funext fun j => propext ?_,rfl,rfl⟩
    by_cases a : j = k
    · subst a
      simp only [rowE,lt_irrefl,and_false,or_false,lt_add_one,and_true]
      tauto
    · simp [rowE,below a]

theorem stepI (s : 4*H ≤ n) (h : n < N) (k : ℤ) : Via Q (l.rowI n k).field (l.rowI n (k+1)).field ∅ 0 := by
  have fk (k) := fineI (l := l) (by omega) h k
  have other (j) (q : j ≠ k) : Same (l.rowI n k) (l.rowI n (k+1)) j := by simp [Same,rowI,below q]
  by_cases lk : l.live n k
  swap
  · refine via_idle (fk _) (fk _) (fun j => ?_) ⟨rfl,rfl,rfl⟩
    by_cases a : j = k
    · subst a; exact ⟨.rfl,fun q => absurd q lk⟩
    · exact other j a
  have down (l1 : l.live n (k-1)) : l.load (n+1) (k-1) ≤ l.load n (k-1) := load_down (by omega) h l1.1 l1.2
  by_cases rel : ∃ w, l.call k (n+1) w ∧ l.on w k ∧ l.lev w k ≠ l.lev (n+1) k
  · obtain ⟨w,ca,ow,ne⟩ := rel
    have o := read_on (by omega) h lk.1 lk.2 ca
    obtain ⟨a,b⟩ := free_right s h ca o ow ne
    obtain ⟨c,d⟩ := free_left s h ca o ow ne
    refine via_one (fk _) (fk _) (act_release (i := k) (fk k) other ⟨rfl,rfl,rfl⟩ lk lk (by simpa [rowI] using a)
      (by simpa [rowI] using c) (fun q => ?_) fun q => ?_)
    · obtain ⟨x,y,z⟩ := b q
      exact ⟨⟨x,lk,real_live (by omega) h y⟩,by simpa [rowI] using z⟩
    · obtain ⟨x,y,z⟩ := d q
      have l1 := real_live (by omega) h y
      refine ⟨⟨x,l1,by rwa [show k-1+1 = k by ring]⟩,?_⟩
      have := down l1
      simp only [rowI,lt_irrefl,ite_false,show k-1 < k by omega,ite_true]
      omega
  have lev : l.load (n+1) k = l.load n k := by
    by_cases r : ∃ w, l.call k (n+1) w ∧ l.on w k
    · obtain ⟨w,ca,ow⟩ := r
      have o := read_on (by omega) h lk.1 lk.2 ca
      have e := load_read (u := n+1) (by have := l.pos; omega) ca o
      rw [show n+1-1 = n by omega] at e
      rw [load_over ca le_rfl (by have := l.long ca; have := l.pos; omega) ow,e]
      by_contra ne
      exact rel ⟨w,ca,ow,ne⟩
    · exact load_same (by omega) h r lk.1 lk.2
  have rn := right_next (l := l) (i := k) (by omega) h lk.2
  have ln := left_next (l := l) (i := k) (by omega) h lk.2
  let c : Shape := {l.rowI n k with right := (l.rowI n (k+1)).right}
  have fc : c.Fine Q := by obtain ⟨a,b,c,d,e⟩ := fk k; exact ⟨a,b,c,d,e⟩
  have o1 (j) (q : j ≠ k) : Same (l.rowI n k) c j := by simp [Same,rowI,c,below q]
  have o2 (j) (q : j ≠ k) : Same c (l.rowI n (k+1)) j := by simp [Same,rowI,c,below q]
  have one : Via Q (l.rowI n k).field c.field ∅ 0 := by
    by_cases q : (∃ w, l.clears k (n+1) w) ∧ ¬l.hidR (n+1) k
    · obtain ⟨⟨w,cl⟩,hh⟩ := q
      refine via_one (fk _) fc (act_clear_right (i := k) (fk k) o1 ⟨rfl,rfl,rfl⟩ lk lk rfl ?_ .rfl fun q => ?_)
      · simp only [rowI,c,lt_add_one,ite_true]
        exact fun q => (rn.mp q).2 ⟨⟨w,cl⟩,hh⟩
      · obtain ⟨x,y,z⟩ := read_right (by omega) h cl hh q
        exact ⟨⟨x,lk,real_live (by omega) h y⟩,by simpa [rowI] using z⟩
    · refine via_idle (fk _) fc (fun j => ?_) ⟨rfl,rfl,rfl⟩
      by_cases a : j = k
      · subst a
        refine ⟨.rfl,fun _ => ⟨rfl,?_,.rfl⟩⟩
        simp only [rowI,c,lt_irrefl,ite_false,lt_add_one,ite_true]
        rw [rn]
        exact ⟨fun z => ⟨z,q⟩,And.left⟩
      · exact o1 j a
  have two' : Via Q c.field (l.rowI n (k+1)).field ∅ 0 := by
    have lv : (l.rowI n (k+1)).lev k = c.lev k := by simpa [rowI,c] using lev
    by_cases q : (∃ w, l.clears k (n+1) w) ∧ ¬l.hidL (n+1) k
    · obtain ⟨⟨w,cl⟩,hh⟩ := q
      refine via_one fc (fk _) (act_clear_left (i := k) fc o2 ⟨rfl,rfl,rfl⟩ lk lk lv .rfl ?_ fun q => ?_)
      · simp only [rowI,lt_add_one,ite_true]
        exact fun q => (ln.mp q).2 ⟨⟨w,cl⟩,hh⟩
      · obtain ⟨x,y,z⟩ := read_left (by omega) h cl hh q
        have l1 := real_live (by omega) h y
        refine ⟨⟨x,l1,by rwa [show k-1+1 = k by ring]⟩,?_⟩
        have := down l1
        simp only [rowI,c,lt_irrefl,ite_false,show k-1 < k by omega,ite_true]
        omega
    · refine via_idle fc (fk _) (fun j => ?_) ⟨rfl,rfl,rfl⟩
      by_cases a : j = k
      · subst a
        refine ⟨.rfl,fun _ => ⟨lv.symm,.rfl,?_⟩⟩
        simp only [rowI,c,lt_irrefl,ite_false,lt_add_one,ite_true]
        rw [ln]
        exact ⟨fun z => ⟨z,q⟩,And.left⟩
      · exact o2 j a
  exact (one.trans two').mono (Set.empty_subset _) le_rfl

theorem side_one (a : l.kidL n i) (b : l.kidR n i) : False := by
  obtain ⟨w,a⟩ := a
  obtain ⟨w',b⟩ := b
  have x := l.long a.1.1; have y := l.long b.1.1; have := l.pos
  obtain ⟨_,rfl⟩ := uniq a.1.1 le_rfl (by omega) b.1.1 le_rfl (by omega)
  exact b.2.1 a.2.1

/-- A child whose donor lost its rear by a retirement. -/
def strayL (l : Life Q G L H M D N) (b : Bool) (n : ℕ) : Prop := l.kidL n (l.mid b+2) ∧ ∃ v, l.ret b v ∧ v ≤ n ∧ n ≤ v+2*H
def strayR (l : Life Q G L H M D N) (b : Bool) (n : ℕ) : Prop := l.kidR n (l.mid b-2) ∧ ∃ v, l.ret b v ∧ v ≤ n ∧ n ≤ v+2*H

theorem stepJ (s : 3*H ≤ n) (h : n < N) (k : ℤ) : Via Q (l.rowJ n k).field (l.rowJ n (k+1)).field ∅
    (((if k = l.mid true+2 ∧ l.strayL true (n+1) then 1 else 0)+(if k = l.mid true-2 ∧ l.strayR true (n+1) then 1 else 0))+
      ((if k = l.mid false+2 ∧ l.strayL false (n+1) then 1 else 0)+(if k = l.mid false-2 ∧ l.strayR false (n+1) then 1 else 0))) := by
  have fk (k) := fineJ (l := l) s h k
  have other (j) (q : j ≠ k) : Same (l.rowJ n k) (l.rowJ n (k+1)) j := by simp [Same,rowJ,below q]
  have lv {j} (o : l.on (n+1) j) := real_live (l := l) (i := j) (by omega) h o
  by_cases a : l.kidL (n+1) k
  · have nb : ¬l.kidR (n+1) k := fun b => side_one a b
    obtain ⟨o,r,q,sm,re,ld,off,k0,kQ⟩ := kid_left (by omega) a
    have kk : l.kid (n+1) k := kid_iff.mpr (.inl a)
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by ring⟩
    simp only [show j+1-1 = j by ring,show j+1-2 = j-1 by ring] at o r q sm re ld
    have empty : ¬(l.rowJ n (j+1)).on (j+1) := by
      rintro (g|⟨_,g⟩)
      · exact kid_off kk g
      · omega
    have links (t) (p : t ≠ j) (q : t ≠ j+1) : (l.rowJ n (j+1+1)).link t ↔ (l.rowJ n (j+1)).link t := by
      simp only [rowJ,below q,below (show t+1 ≠ j+1 by omega)]
    by_cases or : l.orphan (n+1) (n+1) (j-1)
    swap
    · obtain ⟨re,o2⟩ := re.resolve_right or
      refine (via_one (fk _) (fk _) (act_give (i := j) other (.inl (lv o)) r q sm ?_ empty (.inr ⟨kk,by omega⟩) ld
        (fun q => off q.1) (fun q => off q.1) (.inr (.inl ⟨a,by omega⟩)) links (.inr ⟨⟨a,or⟩,by omega⟩) (fun t p => ?_) ?_)).mono subset_rfl (Nat.zero_le _)
      · exact .inl ⟨re,lv o2,by rw [show j-1+1 = j by ring]; exact lv o⟩
      · simp only [rowJ,below (show t+1 ≠ j+1 by omega)]
      · refine funext fun t => propext ?_
        by_cases e : t = j+1
        · subst e; simp [rowJ,nb]
        · simp [rowJ,below e]
    · refine (Via.odd (e := (fun _ => False,fun _ => False,True)) (fk _) (fk _) trivial (sprout_odd (k := j) (fk _).neat.1 (fk _).neat.1
        (Shape.on_iff.mpr (.inl (lv o))) (Shape.cell_none.mpr empty) (Shape.on_iff.mpr (.inr ⟨kk,by omega⟩))
        (fun i p => by rw [Shape.on_iff,Shape.on_iff]; exact (other i p).1.symm) (.inr (.inl ⟨a,by omega⟩)) links)
        (fun f => empty ((fk _).tie j (f j (by omega) (by omega))).2) fun f => Shape.cell_none.mp (f j) (.inl (lv o))).mono
          (Set.empty_subset _) ?_
      obtain ⟨x,e,st⟩ := or
      have e : j+1 = l.mid x+2 := by omega
      have st : l.strayL x (n+1) := ⟨e ▸ a,st⟩
      cases x
      · rw [ite_eq_left (show j+1 = l.mid false+2 ∧ l.strayL false (n+1) from ⟨e,st⟩)]; omega
      · rw [ite_eq_left (show j+1 = l.mid true+2 ∧ l.strayL true (n+1) from ⟨e,st⟩)]; omega
  by_cases b : l.kidR (n+1) k
  · obtain ⟨o,r,q,sm,re,ld,off,k0,kQ⟩ := kid_right (by omega) b
    have kk : l.kid (n+1) k := kid_iff.mpr (.inr b)
    obtain ⟨j,rfl⟩ : ∃ j, k = j-1 := ⟨k+1,by ring⟩
    simp only [show j-1+1 = j by ring,show j-1+2 = j+1 by ring] at o r q sm re ld fk other ⊢
    have empty : ¬(l.rowJ n (j-1)).on (j-1) := by
      rintro (g|⟨_,g⟩)
      · exact kid_off kk g
      · omega
    have links (t) (p : t ≠ j-1) (q : t ≠ j-2) : (l.rowJ n j).link t ↔ (l.rowJ n (j-1)).link t := by
      have e1 : t+1 < j ↔ t+1 < j-1 := by omega
      have e2 : t < j ↔ t < j-1 := by omega
      simp [rowJ,e1,e2]
    by_cases or : l.orphan (n+1) (n+1) (j+1)
    swap
    · obtain ⟨re,o2⟩ := re.resolve_right or
      refine (via_one (fk _) (fk _) (act_back (i := j) other (.inl (lv o)) r q sm (.inl ⟨re,lv o,lv o2⟩) empty (.inr ⟨kk,by omega⟩) ld
        (fun q => off q.1) (fun q => off q.1) (.inr (.inr ⟨b,by omega⟩)) links (.inr ⟨⟨b,by rwa [show j-1+2 = j+1 by ring]⟩,by omega⟩) (fun t p => ?_) ?_)).mono subset_rfl (Nat.zero_le _)
      · have e2 : t < j ↔ t < j-1 := by omega
        simp [rowJ,e2]
      · refine funext fun t => propext ?_
        by_cases e : t+1 = j-1
        · simp [rowJ,e,a]
        · have e1 : t+1 < j ↔ t+1 < j-1 := by omega
          simp [rowJ,e1]
    · refine (Via.odd (e := (fun _ => False,fun _ => False,True)) (fk _) (fk _) trivial (sprout_odd' (k := j) (fk _).neat.1 (fk _).neat.1
        (Shape.on_iff.mpr (.inl (lv o))) (Shape.cell_none.mpr empty) (Shape.on_iff.mpr (.inr ⟨kk,by omega⟩))
        (fun i p => by rw [Shape.on_iff,Shape.on_iff]; exact (other i p).1.symm) (.inr (.inr ⟨b,by omega⟩)) links)
        (fun f => empty ((fk _).tie (j-1) (f (j-1) (by omega) (by omega))).1) fun f => Shape.cell_none.mp (f j) (.inl (lv o))).mono
          (Set.empty_subset _) ?_
      obtain ⟨x,e,st⟩ := or
      have e : j-1 = l.mid x-2 := by omega
      have st : l.strayR x (n+1) := ⟨e ▸ b,st⟩
      cases x
      · rw [ite_eq_left (show j-1 = l.mid false-2 ∧ l.strayR false (n+1) from ⟨e,st⟩)]; omega
      · rw [ite_eq_left (show j-1 = l.mid true-2 ∧ l.strayR true (n+1) from ⟨e,st⟩)]; omega
  · have nk : ¬l.kid (n+1) k := fun q => (kid_iff.mp q).elim a b
    refine (via_idle (fk _) (fk _) (fun j => ?_) ⟨funext fun j => propext ?_,funext fun j => propext ?_,funext fun j => propext ?_⟩).mono subset_rfl (Nat.zero_le _)
    · by_cases e : j = k
      · subst e; simp [Same,rowJ,nk]
      · exact other j e
    all_goals
      by_cases e : j = k
      · subst e; simp [rowJ,b,below (show j+1 ≠ j by omega)]
      by_cases e' : j+1 = k
      · subst e'; simp [rowJ,a,below e]
      · simp only [rowJ,below e,below e']

/-- The odd events of one special site which lead to the date n. -/
def odd1 (l : Life Q G L H M D N) (b : Bool) (n : ℕ) : ℕ :=
  (if l.ret b n then 2 else 0)+((if l.strayL b n then 1 else 0)+(if l.strayR b n then 1 else 0))

/-- The odd events which lead to the date n. -/
def odds' (l : Life Q G L H M D N) (n : ℕ) : ℕ := l.odd1 true n+l.odd1 false n

/-- From one date to the next. -/
theorem walk (q0 : 0 ≤ Q) (s : 4*H ≤ n) (h : n < N) (tn : l.Torn n) : Via Q (l.row n).field (l.row (n+1)).field
    {z | ∃ k, 0 ≤ k ∧ k < Q ∧ l.died (n+1) k ∧ z = ((l.rowC n k).field,bell l n k)} (l.odds' (n+1)) := by
  have hn := h.le
  have h2 : 2*H ≤ n := by omega
  have h3 : 3*H ≤ n := by omega
  have dr {i} (d : l.died (n+1) i) : 0 ≤ i ∧ i < Q := here_range (.inl (died_on d))
  have kr {i} (d : l.kid (n+1) i) : 0 ≤ i ∧ i < Q := here_range (kid_here d)
  have lr {i} (d : l.live n i) : 0 ≤ i ∧ i < Q := here_range d.1
  have g0 : Via Q (l.row n).field (l.rowA n 0).field ∅ 0 := by
    refine via_idle (row_fine hn) (fineA hn _) (fun i => ⟨.rfl,fun o => ⟨rfl,?_,.rfl⟩⟩) ⟨rfl,rfl,rfl⟩
    have := (here_range (l := l) o).1
    simp [rowA,row,show ¬i < 0 by omega]
  have g1 : Via Q (l.rowA n Q).field (l.rowB n 0).field ∅ 0 := by
    refine via_idle (fineA hn _) (fineB hn _) (fun i => ⟨.rfl,fun o => ⟨rfl,?_,?_⟩⟩) ⟨rfl,rfl,rfl⟩
    · have := (here_range (l := l) o).2; simp [rowA,rowB,this]
    · have := (here_range (l := l) o).1; simp [rowA,rowB,row,show ¬i < 0 by omega]
  have g2 : Via Q (l.rowB n Q).field (l.rowC n 0).field ∅ (if ∃ b, l.ret b (n+1) then 1 else 0) := by
    have a1 (i) : ¬(l.died (n+1) i ∧ i < 0) := fun q => by have := (dr q.1).1; omega
    have a2 (i) : ¬(l.dropR n i ∧ i+1 < 0) := fun q => by have := (dr q.1.2.2).1; omega
    have a3 (i) : ¬(l.dropL n i ∧ i-1 < 0) := fun q => by have := (dr q.1.2.2).1; omega
    have cells (i) : Same (l.rowB n Q) (l.rowC n 0) i := by
      refine ⟨?_,fun o => ⟨rfl,?_,?_⟩⟩
      · simp [rowB,row,rowC,a1]
      · simp [rowB,rowC,a2]
      · have := (here_range (l := l) o).2; simp only [rowB,rowC,a3,this,not_false_eq_true,and_true]
    have lk : (l.rowC n 0).link = (l.rowB n Q).link := funext fun i => propext (by simp only [rowB,row,rowC,a1,not_false_eq_true,and_true])
    by_cases re : ∃ b, l.ret b (n+1)
    · obtain ⟨x,rx⟩ := re
      obtain ⟨u,c,o,_⟩ := l.gone (by omega) rx
      have := l.long c; have := l.short c; have := l.pos
      have on : l.on n (l.mid x) := (l.held c (show u ≤ n by omega) (by omega)).1.mpr o
      rw [ite_eq_left ⟨x,rx⟩]
      exact (Via.odd (e := (fun _ => False,fun _ => False,True)) (fineB hn _) (fineC hn _) trivial
        (forget_odd (funext fun i => (cells i).cell) lk) tn
        fun f => Shape.cell_none.mp (f (l.mid x)) (.inl on)).mono (Set.empty_subset _) le_rfl
    · rw [ite_eq_right re]
      have nr (i : ℤ) : ¬∃ b, i = l.mid b ∧ l.ret b (n+1) := fun ⟨b,_,r⟩ => re ⟨b,r⟩
      refine via_idle (fineB hn _) (fineC hn _) cells ⟨lk,?_,?_⟩
      all_goals exact funext fun i => propext (by simp only [rowB,row,rowC,keepL,keepR,nr,a1,not_false_eq_true,and_true])
  have g3 : Via Q (l.rowC n Q).field (l.rowE n 0).field ∅ 0 := by
    have a1 (i) : (l.died (n+1) i ∧ i < Q) ↔ l.died (n+1) i := ⟨And.left,fun q => ⟨q,(dr q).2⟩⟩
    have a2 (i) : (l.dropR n i ∧ i+1 < Q) ↔ l.dropR n i := ⟨And.left,fun q => ⟨q,(dr q.2.2).2⟩⟩
    have a3 (i) : (l.dropL n i ∧ i-1 < Q) ↔ l.dropL n i := ⟨And.left,fun q => ⟨q,(dr q.2.2).2⟩⟩
    refine via_idle (fineC hn _) (fineE hn _) (fun i => ⟨?_,fun o => ⟨rfl,?_,?_⟩⟩) ⟨?_,?_,?_⟩
    · simp only [rowC,rowE,live,a1]
    · simp only [rowC,rowE,right2,a2]
    · simp only [rowC,rowE,left2,a3]
    · refine funext fun i => propext ?_
      simp only [rowC,rowE,two,a1]
      refine ⟨fun q => q.elim id fun q => ?_,.inl⟩
      have := (lr q.1.2.1).1; omega
    all_goals exact funext fun i => propext (by simp only [rowC,rowE,two,a1])
  have g4 : Via Q (l.rowE n Q).field (l.rowI n 0).field ∅ 0 := by
    refine via_idle (fineE hn _) (fineI h2 h _) (fun i => ⟨.rfl,fun o => ?_⟩) ⟨?_,rfl,rfl⟩
    · have := (lr o).1; simp [rowE,rowI,show ¬i < 0 by omega]
    · refine funext fun i => propext ⟨fun q => .inr ⟨q,(lr q.2.1).2⟩,fun q => q.elim (fun q => ?_) And.left⟩
      obtain ⟨x,y⟩ := link_here hn q.1
      exact ⟨link_next h2 h q.1 q.2.1 q.2.2,⟨x,q.2.1⟩,⟨y,q.2.2⟩⟩
  have g5 : Via Q (l.rowI n Q).field (l.rowJ n 0).field ∅ 0 := by
    have a1 (i) : ¬(l.kid (n+1) i ∧ i < 0) := fun q => by have := (kr q.1).1; omega
    have a2 (i) : ¬(l.kidL (n+1) i ∧ i < 0) := fun q => a1 i ⟨kid_iff.mpr (.inl q.1),q.2⟩
    have a3 (i) : ¬(l.kidR (n+1) i ∧ i < 0) := fun q => a1 i ⟨kid_iff.mpr (.inr q.1),q.2⟩
    refine via_idle (fineI h2 h _) (fineJ h3 h _) (fun i => ⟨?_,fun o => ?_⟩) ⟨?_,?_,?_⟩
    · simp only [rowI,rowJ,a1,or_false]
    · have := (lr o).2; simp [rowI,rowJ,this]
    · exact funext fun i => propext (by simp only [rowI,rowJ,a2,a3,or_false])
    · refine funext fun i => propext ⟨fun q => q.elim id fun q => (a2 _ ⟨q.1.1,q.2⟩).elim,.inl⟩
    · refine funext fun i => propext ⟨fun q => q.elim id fun q => (a3 _ ⟨q.1.1,q.2⟩).elim,.inl⟩
  have g6 : Via Q (l.rowJ n Q).field (l.row (n+1)).field ∅ 0 := by
    have a1 (i) : (l.kid (n+1) i ∧ i < Q) ↔ l.kid (n+1) i := ⟨And.left,fun q => ⟨q,(kr q).2⟩⟩
    have a2 (i) : (l.kidL (n+1) i ∧ i < Q) ↔ l.kidL (n+1) i := ⟨And.left,fun q => ⟨q,(kr (kid_iff.mpr (.inl q))).2⟩⟩
    have a3 (i) : (l.kidR (n+1) i ∧ i < Q) ↔ l.kidR (n+1) i := ⟨And.left,fun q => ⟨q,(kr (kid_iff.mpr (.inr q))).2⟩⟩
    refine via_idle (fineJ h3 h _) (row_fine h) (fun i => ⟨?_,fun _ => ⟨rfl,.rfl,.rfl⟩⟩) ⟨?_,?_,?_⟩
    · simp only [rowJ,a1]; exact (here_next h2 h).symm
    · refine funext fun i => propext ?_
      simp only [rowJ,row,a2,a3]
      constructor
      · intro q
        obtain ⟨x,y⟩ := link_here h q
        rcases (here_next h2 h).mp y with y|y
        · rcases (here_next h2 h).mp x with x|x
          · exact .inl ⟨q,x,y⟩
          · exact .inr (.inr ((link_left_kid x).mp q))
        · exact .inr (.inl ((link_right_kid y).mp q))
      · rintro (q|q|q)
        · exact q.1
        · exact (link_right_kid (kid_iff.mpr (.inl q))).mpr q
        · exact (link_left_kid (kid_iff.mpr (.inr q))).mpr q
    · refine funext fun i => propext ((gave_next h2 h).trans ?_)
      have := a2 (i+1)
      simp only [rowJ,two]
      tauto
    · refine funext fun i => propext ((took_next h2 h).trans ?_)
      have := a3 i
      simp only [rowJ,two]
      tauto
  have sA := Via.sweep0 (fun k => (l.rowA n k).field) q0 fun i _ _ => stepA hn i
  have sB := Via.sweep0 (fun k => (l.rowB n k).field) q0 fun i _ _ => stepB hn i
  have sC := Via.sweep (fun k => (l.rowC n k).field) _ _ q0 fun i _ _ => stepC s h tn i
  have sE := Via.sweep0 (fun k => (l.rowE n k).field) q0 fun i _ _ => stepE hn i
  have sI := Via.sweep0 (fun k => (l.rowI n k).field) q0 fun i _ _ => stepI s h i
  have sJ := Via.sweep (fun k => (l.rowJ n k).field) (fun _ => ∅) _ q0 fun i _ _ => stepJ h3 h i
  have c1 (b) := one_site Q.toNat (l.mid b) (l.ret b (n+1))
  have c2 (b) := one_site Q.toNat (l.mid b+2) (l.strayL b (n+1))
  have c3 (b) := one_site Q.toNat (l.mid b-2) (l.strayR b (n+1))
  have c1t := c1 true; have c1f := c1 false; have c2t := c2 true; have c2f := c2 false; have c3t := c3 true; have c3f := c3 false
  have e : (if ∃ b, l.ret b (n+1) then 1 else 0) ≤ (if l.ret true (n+1) then 1 else 0)+(if l.ret false (n+1) then 1 else 0) := by
    by_cases r1 : l.ret true (n+1)
    · rw [ite_eq_left r1]; split <;> omega
    · by_cases r2 : l.ret false (n+1)
      · rw [ite_eq_left r2]; split <;> omega
      · rw [ite_eq_right (by rintro ⟨_|_,r⟩ <;> contradiction)]; omega
  refine ((((((g0.trans sA).trans g1).trans sB).trans g2).trans sC).trans
    ((((((g3.trans sE).trans g4).trans sI).trans g5).trans sJ).trans g6)).mono ?_
    (by
      simp only [Finset.sum_add_distrib]; unfold odds' odd1
      by_cases r1 : l.ret true (n+1) <;> by_cases r2 : l.ret false (n+1) <;>
        simp only [r1,r2,ite_true,ite_false] at c1t c1f e ⊢ <;> omega)
  rintro z ⟨k,a,b,c,d⟩
  exact .inl (.inr ⟨k,a,b,c,d⟩)

end
end Gacs.Paper.SteadyBirth.Erosion.Life
