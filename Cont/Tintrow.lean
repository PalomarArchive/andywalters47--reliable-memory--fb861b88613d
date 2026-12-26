module

public import Cont.Tinted2

/-! **The claims of a class are a lawful row**, also while other cells of the row are converted. So few claims of the class die out. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k i : ℤ} {a N n m u w u' w' b e : ℕ} {t v : Time} {dir : Bool} {κ : ℕ → ℤ → Prop}

namespace Tint
variable (W : Tint j z a (warmup j+N) κ)
include W

theorem act_of (n0 : 2*highN j.s ≤ n) (nN : n < N) (i0 : 0 ≤ i) (iQ : i < j.s.Q)
    (ne : j.A.h (pt j z i) (date a (warmup j+(n+1))) ≠ j.A.h (pt j z i) (date a (warmup j+n)))
    (on : claim j z i (date a (warmup j+n)) ∨ claim j z i (date a (warmup j+(n+1)))) : ∃ u, Acts j z a N i u (n+1) := by
  have e : ∃ r, Call j z a i r (warmup j+(n+1)) := W.call_of (n := warmup j+n) (by omega) (by omega)
    (by omega) (by omega) (next_date (n := warmup j+n) ne) (on.imp And.left And.left)
  have c := Nat.find_spec e
  have s := c.spread
  have pos := lag_pos j.s
  obtain ⟨u,hu⟩ : ∃ u, Nat.find e = warmup j+u := ⟨Nat.find e-warmup j,by omega⟩
  rw [hu] at c s
  refine ⟨u,i0,iQ,by omega,by omega,?_,c,fun r h => by rw [←hu]; exact Nat.find_min' e h⟩
  refine on.imp_left fun x => ?_
  rwa [←(same_state (j := j) (z := z) (i := i) (a := a) (s.2.2.1 (warmup j+n) (by omega) (by omega))).1]

/-- **The lawful row of a class.** -/
def lawful : Erosion.Life (j.s.Q:ℤ) (lagN j.s) (lowN j.s) (highN j.s) (3200007*highN j.s) (6000*highN j.s) N where
  on n i := claim j z i (date a (warmup j+n)) ∧ κ (warmup j+n) i
  lev n i := lev j z a (warmup j+n) i
  mark n i := mrk j z a (warmup j+n) i
  touch n i := touch j z a (warmup j+n) i ∧ κ (warmup j+n) i ∧ n ≤ N
  call i u w := Acts j z a N i u w
  side w i := ∃ u, Acts j z a N i u w ∧ Birth j z a (warmup j+N) i (warmup j+u) (warmup j+w) false
  mid b := exitSite j b
  ret _ w := w = 0
  pos := lag_pos j.s
  slack := lag_slack j.s
  wide := lag_high j.s
  first h := (claim_range h.1).1
  last h := (claim_range h.1).2
  small _ := lev_le.trans (load_top ..)
  tight h := ⟨⟨h.1.1,h.2.1⟩,h.1.2.1,(W.link (by have := h.2.2; omega) h.1).mp h.2.1⟩
  lasts {n i} l h t p q := by
    refine ⟨⟨p.1,q.1,W.contact_lasts (claim_range p.1).1 (claim_range q.1).2 (n := warmup j+n) (m := warmup j+(n+1))
      (by unfold warmup; omega) (by omega) (by omega) (fun r x y => ?_) (fun r x y => ?_) t.2.1 t.1.2.2⟩,p.2,by omega⟩
    · rcases (by omega : r = warmup j+n ∨ r = warmup j+(n+1)) with e|e <;> rw [e]
      exacts [t.1.1,p.1]
    · rcases (by omega : r = warmup j+n ∨ r = warmup j+(n+1)) with e|e <;> rw [e]
      exacts [t.1.2.1,q.1]
  long c := by have := c.call.spread.1; omega
  short c := by have := c.call.spread.2.1; omega
  inside c := ⟨c.start,c.stop⟩
  apart {i u w u' w'} c c' h := by
    have low := c.low
    have high := c.high
    have stop := c'.stop
    have := W.apart (by omega) (by omega) c.call c'.call (by omega) (by omega) (c'.touched.imp And.left And.left)
    omega
  same {i u u' w} c c' := by have := c.least _ c'.call; have := c'.least _ c.call; omega
  held {i u w v} c l h := by
    have stop := c.stop
    have st (q : ℕ) (x : u ≤ q) (y : q < w) := same_state (c.call.spread.2.2.1 (warmup j+q) (by omega) (by omega))
    have e := st v l h
    have t (on : claim j z i (date a (warmup j+u))) : κ (warmup j+u) i ↔ κ (warmup j+v) i := by
      refine W.same (by omega) (by omega) fun q x y => ?_
      obtain ⟨q,rfl⟩ : ∃ r, q = warmup j+r := ⟨q-warmup j,by omega⟩
      exact (st q (by omega) (by omega)).1.mpr on
    exact ⟨⟨fun x => ⟨e.1.mp x.1,(t (e.1.mp x.1)).mpr x.2⟩,fun x => ⟨e.1.mpr x.1,(t x.1).mp x.2⟩⟩,e.2⟩
  change {i n} n0 nN no := by
    by_cases st : j.A.h (pt j z i) (date a (warmup j+(n+1))) = j.A.h (pt j z i) (date a (warmup j+n))
    · have e := same_state st
      refine ⟨⟨fun x => ⟨e.1.mp x.1,(W.keep (by omega) (e.1.mp x.1) x.1).mpr x.2⟩,
        fun x => ⟨e.1.mpr x.1,(W.keep (by omega) x.1 (e.1.mpr x.1)).mp x.2⟩⟩,e.2⟩
    have off : ¬claim j z i (date a (warmup j+n)) ∧ ¬claim j z i (date a (warmup j+(n+1))) := by
      rw [←not_or]
      intro on
      have r := on.elim claim_range claim_range
      exact no (W.act_of n0 nN r.1 r.2 st on)
    refine ⟨iff_of_false (fun x => off.2 x.1) fun x => off.1 x.1,?_,iff_of_false (fun h => off.2 h.1) fun h => off.1 h.1⟩
    unfold lev
    rw [ite_eq_right off.1,ite_eq_right off.2]
  loads {i u w} c p q := by
    rw [lev_on p.1,lev_on q.1]
    by_cases e : load j z a (warmup j+w) i = load j z a (warmup j+u) i
    · exact .inl e
    obtain ⟨x,y,clean,one⟩ := c.call.release p.1 q.1 e
    have uw := c.call.lt
    have stop := c.stop
    have start := c.start
    have two (dir : Bool) (g : SteadyBirth.inner j i dir) :
        lev j z a (warmup j+u) (mate i dir) ≤ load j z a (warmup j+u) i ∧
          ∀ n, u ≤ n+highN j.s → n ≤ u → touch j z a (warmup j+n) (edge i dir) :=
      ⟨lev_le.trans (W.settled c.low c.high (by omega) p.1 p.2 g clean.1 clean.2).2,fun n l h =>
        W.long_link c.low c.high (by unfold warmup; omega) (by omega) p.1 p.2 clean one g (warmup j+n) (by omega) (by omega)⟩
    refine .inr ⟨x,fun h => y h.2,fun g => ⟨(two true g).1,fun n l h => ⟨(two true g).2 n l h,?_,by omega⟩⟩,
      fun g => ⟨(two false g).1,fun n l h => ⟨(two false g).2 n l h,?_,by omega⟩⟩⟩
    · refine (W.same (by omega) (by omega) fun q x y => ?_).mpr p.2
      obtain ⟨q,rfl⟩ : ∃ r, q = warmup j+r := ⟨q-warmup j,by omega⟩
      exact ((two true g).2 q (by omega) (by omega)).1
    · refine (W.link (by omega) ((two false g).2 n l h)).mpr ?_
      change κ _ (i-1+1)
      rw [show i-1+1 = i by ring]
      refine (W.same (by omega) (by omega) fun q x y => ?_).mpr p.2
      obtain ⟨q,rfl⟩ : ∃ r, q = warmup j+r := ⟨q-warmup j,by omega⟩
      have := ((two false g).2 q (by omega) (by omega)).2.1
      change claim j z (i-1+1) _ at this
      rwa [show i-1+1 = i by ring] at this
  clean {i u w} c p q r s := by
    have uw := c.call.lt
    have stop := c.stop
    have clean := c.call.clears p.1 q.1 r.2 fun h => s ⟨q.1,h⟩
    rw [lev_on p.1]
    have two (dir : Bool) (g : SteadyBirth.inner j i dir) :=
      W.settled c.low c.high (by omega) p.1 p.2 g clean.1 clean.2
    refine ⟨fun g => ⟨⟨(two true g).1,p.2,by omega⟩,lev_le.trans (two true g).2⟩,
      fun g => ⟨⟨(two false g).1,(W.link (by omega) (two false g).1).mpr ?_,by omega⟩,lev_le.trans (two false g).2⟩⟩
    change κ _ (i-1+1)
    rw [show i-1+1 = i by ring]
    exact p.2
  dead {i u w} c p q := by
    have stop := c.stop
    have uw := c.call.lt
    have off : ¬claim j z i (date a (warmup j+w)) := fun h => q ⟨h,(W.through c.call (by omega) p.1 h).mp p.2⟩
    refine .inr ?_
    rcases W.dead c.low c.high (by omega) c.call p.1 off with r|h
    · exact (W.off (by omega) r p.2).elim
    · exact (side_or.mp h).imp (fun x => ⟨x.1,fun y => x.2 y.1⟩) fun x => ⟨x.1,fun y => x.2 y.1⟩
  gone {b v} l h := by have := highN_pos j; omega
  calm v0 h := by omega
  born {i u w} c p q := by
    have uw := c.call.lt
    have stop := c.stop
    have start := c.start
    have H := lag_high j.s
    have s := c.call.spread
    have wu : warmup j = 50*highN j.s := rfl
    have off : ¬claim j z i (date a (warmup j+u)) := fun h => p ⟨h,(W.through c.call (by omega) h q.1).mpr q.2⟩
    have cases' : ∃ dir, Birth j z a (warmup j+N) i (warmup j+u) (warmup j+w) dir ∧
        (dir = false ↔ ∃ u, Acts j z a N i u w ∧ Birth j z a (warmup j+N) i (warmup j+u) (warmup j+w) false) := by
      by_cases l : ∃ u, Acts j z a N i u w ∧ Birth j z a (warmup j+N) i (warmup j+u) (warmup j+w) false
      · obtain ⟨u',c',b⟩ := l
        have : u' = u := by have := c.least _ c'.call; have := c'.least _ c.call; omega
        subst this
        exact ⟨false,b,iff_of_true rfl ⟨_,c',b⟩⟩
      · obtain ⟨dir,b⟩ := W.birth c.low c.high (by omega) (by omega) c.call off q.1 q.2
        refine ⟨dir,b,iff_of_false (fun e => l ⟨u,c,by rwa [e] at b⟩) l⟩
    obtain ⟨dir,b,side⟩ := cases'
    have hd := W.donor_hue (by omega) (by omega) c.call b q.2
    have near (n : ℕ) (x : u ≤ n+highN j.s) (y : n ≤ u+4*highN j.s) (e : n ≤ N) :
        (claim j z (mate i dir) (date a (warmup j+n)) ∧ κ (warmup j+n) (mate i dir)) ∧
          touch j z a (warmup j+n) (edge (mate i dir) dir) := by
      have T (q : ℕ) (x : warmup j+u ≤ q+highN j.s) (y : q ≤ warmup j+u+4*highN j.s) (e : q ≤ warmup j+N) :=
        W.rear b.low b.high (by omega) (by omega) b.donor hd b.gives b.sign q x y e
      have C (q : ℕ) (x : warmup j+u ≤ q+highN j.s) (y : q ≤ warmup j+u+4*highN j.s) (e : q ≤ warmup j+N) :=
        (partner_of (T q x y e)).1
      refine ⟨⟨C _ (by omega) (by omega) (by omega),?_⟩,T _ (by omega) (by omega) (by omega)⟩
      rcases le_total n u with g|g
      · exact (W.same (by omega) (by omega) fun q x y => C q (by omega) (by omega) (by omega)).mpr hd
      · exact (W.same (by omega) (by omega) fun q x y => C q (by omega) (by omega) (by omega)).mp hd
    have main : lev j z a (warmup j+w) i = lev j z a (warmup j+u) (mate i dir)+1 ∧
        lev j z a (warmup j+u) (mate i dir) < Erosion.top ∧ ¬mrk j z a (warmup j+u) (mate i dir) ∧
        (0 < lev j z a (warmup j+u) (mate i dir) → w+2*highN j.s ≤ N →
          mrk j z a (warmup j+(w+2*highN j.s)) (mate i dir)) := by
      rw [lev_on q.1,lev_on b.donor]
      refine ⟨b.count _ le_rfl (by omega) (by omega),b.gives.2.2.2.1,fun h => ?_,fun g e => ?_⟩
      · have := b.gives.2.2.2.2.1
        exact Bool.false_ne_true (this.symm.trans h.2)
      · have := W.mark (by omega) c.call b hd g (by omega)
        rw [Nat.add_assoc] at this
        exact ⟨W.donor_lives (by omega) b (by omega) (by omega) (by omega),this⟩
    have hw : κ (warmup j+w) (mate i dir) := (near w (by omega) (by omega) (by omega)).1.2
    have hr (n : ℕ) (x : u ≤ n+highN j.s) (y : n ≤ u+4*highN j.s) (e : n ≤ N) : κ (warmup j+n) (edge (mate i dir) dir) := by
      obtain ⟨⟨_,h⟩,t⟩ := near n x y e
      have l := W.link (by omega) t
      cases dir
      · simp only [edge,mate,Bool.false_eq_true,ite_false] at l h ⊢
        rw [show i-1-1+1 = i-1 by ring] at l
        exact l.mpr h
      · exact h
    refine ⟨fun h => b.plain h.2,fun n x y z => b.empty (warmup j+n) (by omega) (by omega) z.1,?_⟩
    cases dir
    · have e : edge (mate i false) false = i-2 := by simp only [edge,mate,Bool.false_eq_true,ite_false]; ring
      rw [e] at near hr
      exact .inl ⟨side.mp rfl,main.1,main.2.1,main.2.2.1,⟨b.meet,hw,by omega⟩,
        fun n x y z => ⟨(near n x y z).1,.inl ⟨(near n x y z).2,hr n x y z,z⟩⟩,fun x y => .inl (main.2.2.2 x y)⟩
    · exact .inr ⟨fun h => Bool.noConfusion (side.mpr h),main.1,main.2.1,main.2.2.1,⟨b.meet,q.2,by omega⟩,
        fun n x y z => ⟨(near n x y z).1,.inl ⟨(near n x y z).2,hr n x y z,z⟩⟩,fun x y => .inl (main.2.2.2 x y)⟩
  waits {i a' b'} x y e all := by
    have r := claim_range (all a' le_rfl y).1.1
    have := W.waits (b := warmup j+a') (c := warmup j+b') r.1 r.2 (by omega) (by omega) fun n l h => by
      obtain ⟨n,rfl⟩ : ∃ q, n = warmup j+q := ⟨n-warmup j,by omega⟩
      obtain ⟨s,t,g⟩ := all n (by omega) (by omega)
      refine ⟨s.1,s.2,fun h => t ⟨s.1,h⟩,fun h => g ?_⟩
      have h := sides.mp h
      rw [lev_on s.1]
      refine ⟨fun q => ⟨⟨(h.1 q).1,s.2,by omega⟩,lev_le.trans (h.1 q).2⟩,
        fun q => ⟨⟨(h.2 q).1,(W.link (by omega) (h.2 q).1).mpr ?_,by omega⟩,lev_le.trans (h.2 q).2⟩⟩
      change κ _ (i-1+1)
      rw [show i-1+1 = i by ring]
      exact s.2
    omega
  falls {i a' b'} x y e all := by
    have r := claim_range (all a' le_rfl y).1.1
    have := W.falls (b := warmup j+a') (c := warmup j+b') r.1 r.2 (by omega) fun n l h => by
      obtain ⟨n,rfl⟩ : ∃ q, n = warmup j+q := ⟨n-warmup j,by omega⟩
      obtain ⟨s,t,g⟩ := all n (by omega) (by omega)
      refine ⟨s.1,s.2,t.2,side_or.mpr (g.imp (fun x => ⟨x.1,fun y => x.2 ⟨y,s.2,by omega⟩⟩) fun x => ⟨x.1,fun y => x.2 ⟨y,?_,by omega⟩⟩)⟩
      refine (W.link (by omega) y).mpr ?_
      change κ _ (i-1+1)
      rw [show i-1+1 = i by ring]
      exact s.2
    omega

/-- **Few claims of a class die out**, whatever the other cells do. -/
theorem few (wide : 160000000000000000 ≤ j.s.Q)
    (long : 4*highN j.s+1000000000*(j.s.Q*highN j.s) ≤ N) {e : ℤ} (w1 : 1 ≤ w) (w2 : w ≤ 2000) (c0 : 0 ≤ e) (cQ : e+w ≤ j.s.Q)
    (few : ∀ n k, warmup j ≤ n → n ≤ warmup j+5*highN j.s → claim j z k (date a n) → κ n k → e ≤ k ∧ k < e+w) :
    ∀ m, warmup j+4*highN j.s+1000000000*(j.s.Q*highN j.s) ≤ m → m ≤ warmup j+N → ∀ k, claim j z k (date a m) → ¬κ m k := by
  have H0 := highN_pos j
  obtain ⟨V,hV⟩ : ∃ V, V = 221*(3200007*highN j.s+4*highN j.s+2+(6000*highN j.s+4*highN j.s+2)) := ⟨_,rfl⟩
  obtain ⟨e1,e2,_,_,_⟩ := cut_sums H0 wide hV
  have e3 := few_sums H0 wide w2 hV
  let l := W.lawful
  obtain ⟨k,kB,emp⟩ := Erosion.Life.few_empty (l := l) (by omega) (P := (j.s.Q-3)*highN j.s)
    (B := 1000000000*(j.s.Q*highN j.s)) (b := 1000000001) (V := V) (S := 4*highN j.s) (w := w) (c := e) hV le_rfl long e1
    (fun _ v v' x y a b c => absurd (show v = 0 from a) (by omega)) e2 (by rw [Int.toNat_natCast]; exact e3) c0 cQ w1 (by push_cast; omega)
    (fun i h => by
      rcases h with on|⟨u,v,b,u1,u2⟩
      · exact few _ i (by omega) (by omega) on.1 on.2
      · have sp := l.short b.1
        exact few (warmup j+v) i (by omega) (by omega) b.2.2.1 b.2.2.2)
  intro m m1 m2 i on hc
  obtain ⟨q,rfl⟩ : ∃ q, m = warmup j+q := ⟨m-warmup j,by omega⟩
  exact Erosion.Life.empty_on (l := l) (n := 4*highN j.s+k) (m := q) (by omega) emp (by omega) (by omega) i (.inl ⟨on,hc⟩)

end Tint
end
end Gacs.Paper.SteadyBirth
