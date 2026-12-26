module

public import Cont.Donor
public import Cont.Clocks
public import Cont.Few

/-! **Every real window gives a lawful row**, so its row of claims is complete or empty after a fixed time. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k i : ℤ} {a N n m u w u' w' : ℕ} {t v : Time} {dir : Bool}

/-- The first 50 upper dwells of the window are only used as the past. -/
def warmup (j : Stage p d) : ℕ := 50*highN j.s

/-- The calls which touch a claim, each with its earliest read. -/
structure Acts (j : Stage p d) (z : ℤ) (a N : ℕ) (i : ℤ) (u w : ℕ) : Prop where
  low : 0 ≤ i
  high : i < j.s.Q
  start : highN j.s ≤ u
  stop : w ≤ N
  touched : claim j z i (date a (warmup j+u)) ∨ claim j z i (date a (warmup j+w))
  call : Call j z a i (warmup j+u) (warmup j+w)
  least : ∀ r, Call j z a i r (warmup j+w) → warmup j+u ≤ r

theorem load_top (j : Stage p d) (z : ℤ) (a n : ℕ) (i : ℤ) : load j z a n i ≤ Erosion.top :=
  Nat.lt_succ_iff.mp (j.fields.repair (j.A.h (pt j z i) (date a n))).healing.isLt

def lev (j : Stage p d) (z : ℤ) (a n : ℕ) (i : ℤ) : ℕ := if claim j z i (date a n) then load j z a n i else 0
def mrk (j : Stage p d) (z : ℤ) (a n : ℕ) (i : ℤ) : Prop := claim j z i (date a n) ∧ stamp j z a n i

theorem lev_on (c : claim j z i (date a n)) : lev j z a n i = load j z a n i := ite_eq_left c
theorem lev_le : lev j z a n i ≤ load j z a n i := by unfold lev; split <;> omega

/-- The same letter gives the same claim, load and mark. -/
theorem same_state (h : j.A.h (pt j z i) (date a n) = j.A.h (pt j z i) (date a m)) :
    (claim j z i (date a n) ↔ claim j z i (date a m)) ∧ lev j z a n i = lev j z a m i ∧
      (mrk j z a n i ↔ mrk j z a m i) := by
  have c : claim j z i (date a n) ↔ claim j z i (date a m) := by
    unfold claim member Stage.markAt; rw [h]
  refine ⟨c,?_,?_⟩
  · unfold lev load loadAt; simp only [c,h]
  · unfold mrk stamp markAt; rw [c,h]

/-- The two sides in the form of the row. -/
theorem sides {P : Bool → Prop} : (∀ dir, SteadyBirth.inner j i dir → P dir) ↔
    (i < j.s.Q-1 → P true) ∧ (0 < i → P false) :=
  ⟨fun h => ⟨h true,h false⟩,fun h dir => by cases dir; exacts [h.2,h.1]⟩

theorem side_or {P : Bool → Prop} : (∃ dir, SteadyBirth.inner j i dir ∧ P dir) ↔
    (i < j.s.Q-1 ∧ P true) ∨ (0 < i ∧ P false) :=
  ⟨fun ⟨dir,h⟩ => by cases dir; exacts [.inr h,.inl h],fun h => h.elim (fun h => ⟨true,h⟩) fun h => ⟨false,h⟩⟩

namespace Window
variable (W : Window j z a (warmup j+N))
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

omit W in
omit W in
/-- The site k is retired at this commit. The date 0 stands for all commits before it. -/
def cutAt (j : Stage p d) (z k : ℤ) (a N w : ℕ) : Prop := w = 0 ∨ (w ≤ N ∧ ∃ r, Call j z a k r (warmup j+w) ∧
  retires j z k (date a r) ∧ ¬member j.A (pt j z k) (date a (warmup j+w)))

omit W in
theorem ret_range {r : Time} (h : retires j z k r) : 0 ≤ k ∧ k < j.s.Q := claim_range h.1

omit W in
/-- A retirement near a birth, on the shown dates. -/
theorem cut_near {q r : ℕ} (l : warmup j+u ≤ q+2*highN j.s) (h : q ≤ warmup j+n) (nN : n ≤ N)
    (c : Call j z a k r q) (x : ¬member j.A (pt j z k) (date a q)) (y : retires j z k (date a r)) :
    ∃ v, cutAt j z k a N v ∧ v ≤ n ∧ u ≤ v+2*highN j.s := by
  by_cases e : warmup j ≤ q
  · obtain ⟨v,rfl⟩ : ∃ v, q = warmup j+v := ⟨q-warmup j,by omega⟩
    exact ⟨v,.inr ⟨by omega,r,c,y,x⟩,by omega,by omega⟩
  · exact ⟨0,.inl rfl,by omega,by omega⟩

/-- After a retirement the site lives for 41 upper dwells, once it is back. -/
theorem cut_calm {v u w : ℕ} (v0 : 0 < v) (h : cutAt j z k a N v) (vw : v < w) (c : Acts j z a N k u w)
    (on : claim j z k (date a (warmup j+u))) (off : ¬claim j z k (date a (warmup j+w))) :
    v+8*highN j.s ≤ w := by
  obtain ⟨vN,r,C,re,gone⟩ := h.resolve_left (by omega)
  have cr := ret_range re
  have s := c.call.spread
  have wN := c.stop
  have G := lag_pos j.s
  have wu : warmup j = 50*highN j.s := rfl
  have vu : v < u := by
    by_contra! q
    refine gone ?_
    have := s.2.2.1 (warmup j+v) (by omega) (by omega)
    unfold member; rw [this]; exact on.1
  obtain ⟨m,mu,all,e⟩ := W.life (by omega) (by omega) (by omega) on
  have mv : warmup j+v < m := by
    by_contra! q
    exact gone (all _ q (by omega)).1
  obtain ⟨m,rfl,old⟩ := e.resolve_left (by omega)
  have now := all _ le_rfl mu
  obtain ⟨t,dir,R,_,pr⟩ := W.grant cr.1 cr.2 (by omega) old now
  have tn : ¬member j.A (pt j z k) t := by
    intro x
    refine old ?_
    have m' := max_lt pr.before (date_lt.mpr (Nat.lt_succ_self m) : date a m < date a (m+1))
    unfold member at x ⊢
    rcases le_total t (date a m) with q|q
    · rwa [pr.held _ q (date_lt.mpr (Nat.lt_succ_self m))]
    · obtain ⟨i,l,_,b,s⟩ := grid_of (j := j) q pr.before.le
      have : i = m := by have := date_lt.mp (b.trans_lt pr.before); omega
      subst this
      rwa [s] at x
  have latent := W.graft _ cr.1 cr.2 t _ (date_le.mpr (Nat.zero_le _)) (date_le.mpr (by omega)) pr tn now
  have fresh := newborn (j.physical (atTime j.A.h t) (pt j z k) _ pr.called) latent now.1
  by_contra! soon
  exact off (W.lives cr.1 cr.2 (by omega) (by omega) (by omega) (by omega) now fresh.2 <|
    W.quiet_of (wide j.s) (born_unforged W.fund R.born now.1) (by omega) (by omega))

/-- **The lawful row of a real window.** -/
def lawful : Erosion.Life (j.s.Q:ℤ) (lagN j.s) (lowN j.s) (highN j.s) (3200007*highN j.s) (6000*highN j.s) N where
  on n i := claim j z i (date a (warmup j+n))
  lev n i := lev j z a (warmup j+n) i
  mark n i := mrk j z a (warmup j+n) i
  touch n i := touch j z a (warmup j+n) i
  call i u w := Acts j z a N i u w
  side w i := ∃ u, Acts j z a N i u w ∧ Birth j z a (warmup j+N) i (warmup j+u) (warmup j+w) false
  mid b := exitSite j b
  ret b w := cutAt j z (exitSite j b) a N w
  pos := lag_pos j.s
  slack := lag_slack j.s
  wide := lag_high j.s
  first h := (claim_range h).1
  last h := (claim_range h).2
  small _ := lev_le.trans (load_top ..)
  tight h := ⟨h.1,h.2.1⟩
  lasts {n i} l h t p q := by
    refine ⟨p,q,W.contact_lasts (claim_range p).1 (claim_range q).2 (n := warmup j+n) (m := warmup j+(n+1))
      (by unfold warmup; omega) (by omega) (by omega) (fun r x y => ?_) (fun r x y => ?_) t.2.2⟩
    · rcases (by omega : r = warmup j+n ∨ r = warmup j+(n+1)) with e|e <;> rw [e]
      exacts [t.1,p]
    · rcases (by omega : r = warmup j+n ∨ r = warmup j+(n+1)) with e|e <;> rw [e]
      exacts [t.2.1,q]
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
  held {i u w v} c l h := same_state (c.call.spread.2.2.1 (warmup j+v) (by omega) (by omega))
  change {i n} n0 nN no := by
    by_cases st : j.A.h (pt j z i) (date a (warmup j+(n+1))) = j.A.h (pt j z i) (date a (warmup j+n))
    · exact same_state st
    have off : ¬claim j z i (date a (warmup j+n)) ∧ ¬claim j z i (date a (warmup j+(n+1))) := by
      rw [←not_or]
      intro on
      have r := on.elim claim_range claim_range
      exact no (W.act_of n0 nN r.1 r.2 st on)
    refine ⟨iff_of_false off.2 off.1,?_,iff_of_false (fun h => off.2 h.1) fun h => off.1 h.1⟩
    unfold lev
    rw [ite_eq_right off.1,ite_eq_right off.2]
  loads {i u w} c p q := by
    rw [lev_on p,lev_on q]
    by_cases e : load j z a (warmup j+w) i = load j z a (warmup j+u) i
    · exact .inl e
    obtain ⟨x,y,clean,one⟩ := c.call.release p q e
    have uw := c.call.lt
    have stop := c.stop
    have start := c.start
    have two (dir : Bool) (g : SteadyBirth.inner j i dir) :
        lev j z a (warmup j+u) (mate i dir) ≤ load j z a (warmup j+u) i ∧
          ∀ n, u ≤ n+highN j.s → n ≤ u → touch j z a (warmup j+n) (edge i dir) :=
      ⟨lev_le.trans (W.settled c.low c.high (by omega) p g clean.1 clean.2).2,fun n l h =>
        W.long_link c.low c.high (by unfold warmup; omega) (by omega) p clean one g (warmup j+n) (by omega) (by omega)⟩
    exact .inr ⟨x,fun h => y h.2,two true,two false⟩
  clean {i u w} c p q r s := by
    have uw := c.call.lt
    have stop := c.stop
    have clean := c.call.clears p q r.2 fun h => s ⟨q,h⟩
    rw [lev_on p]
    have two (dir : Bool) (g : SteadyBirth.inner j i dir) :=
      W.settled c.low c.high (by omega) p g clean.1 clean.2
    exact ⟨fun g => ⟨(two true g).1,lev_le.trans (two true g).2⟩,fun g => ⟨(two false g).1,lev_le.trans (two false g).2⟩⟩
  dead {i u w} c p q := by
    have stop := c.stop
    exact (W.dead c.low c.high (by omega) c.call p q).imp (fun r => by
      obtain ⟨b,e⟩ := exit_site r.site
      exact ⟨b,e,.inr ⟨by omega,_,e ▸ c.call,e ▸ r,e ▸ W.lost c.low c.high (by omega) c.call p q⟩⟩) side_or.mp
  gone {b v} l h := by
    obtain ⟨vN,r,C,re,off⟩ := h.resolve_left (by have := lag_pos j.s; have := lag_high j.s; omega)
    have cr := ret_range re
    have s := C.spread
    have G := lag_pos j.s
    have GH := lag_high j.s
    obtain ⟨v,rfl⟩ : ∃ q, v = q+1 := ⟨v-1,by omega⟩
    have before : claim j z (exitSite j b) (date a (warmup j+v)) := by
      have := re.1
      unfold claim member Stage.markAt at this ⊢
      rwa [s.2.2.1 (warmup j+v) (by omega) (by omega)]
    obtain ⟨u,c⟩ := W.act_of (n := v) (by omega) (by omega) cr.1 cr.2 (fun e => off (by
      unfold member; rw [e]; exact before.1)) (.inl before)
    exact ⟨u,c,c.touched.resolve_right fun q => off q.1,fun q => off q.1⟩
  calm v0 h vw c on off := W.cut_calm v0 h vw c on off
  born {i u w} c p q := by
    have uw := c.call.lt
    have stop := c.stop
    have start := c.start
    have cases' : ∃ dir, Birth j z a (warmup j+N) i (warmup j+u) (warmup j+w) dir ∧
        (dir = false ↔ ∃ u, Acts j z a N i u w ∧ Birth j z a (warmup j+N) i (warmup j+u) (warmup j+w) false) := by
      by_cases l : ∃ u, Acts j z a N i u w ∧ Birth j z a (warmup j+N) i (warmup j+u) (warmup j+w) false
      · obtain ⟨u',c',b⟩ := l
        have : u' = u := by have := c.least _ c'.call; have := c'.least _ c.call; omega
        subst this
        exact ⟨false,b,iff_of_true rfl ⟨_,c',b⟩⟩
      · obtain ⟨dir,b⟩ := W.birth c.low c.high (by unfold warmup; omega) (by omega) c.call p q
        refine ⟨dir,b,iff_of_false (fun e => l ⟨u,c,by rwa [e] at b⟩) l⟩
    obtain ⟨dir,b,side⟩ := cases'
    have main : lev j z a (warmup j+w) i = lev j z a (warmup j+u) (mate i dir)+1 ∧
        lev j z a (warmup j+u) (mate i dir) < Erosion.top ∧ ¬mrk j z a (warmup j+u) (mate i dir) ∧
        touch j z a (warmup j+w) (edge i dir) ∧
        (∀ n, u ≤ n+highN j.s → n ≤ u+4*highN j.s → n ≤ N → claim j z (mate i dir) (date a (warmup j+n)) ∧
          (touch j z a (warmup j+n) (edge (mate i dir) dir) ∨ (∃ b, mate (mate i dir) dir = exitSite j b ∧
            ∃ v, cutAt j z (exitSite j b) a N v ∧ v ≤ n ∧ u ≤ v+2*highN j.s))) ∧
        (0 < lev j z a (warmup j+u) (mate i dir) → w+2*highN j.s ≤ N →
          mrk j z a (warmup j+(w+2*highN j.s)) (mate i dir) ∨ (∃ b, mate (mate i dir) dir = exitSite j b ∧
            ∃ v, cutAt j z (exitSite j b) a N v ∧ v ≤ w+2*highN j.s ∧ u ≤ v+2*highN j.s)) := by
      rw [lev_on q,lev_on b.donor]
      have s := c.call.spread
      have H := lag_high j.s
      refine ⟨b.count _ le_rfl (by omega) (by omega),b.gives.2.2.2.1,fun h => ?_,b.meet,fun n x y e =>
        (W.rear_span b.low b.high (by unfold warmup; omega) (by omega) b.donor b.gives b.sign (warmup j+n)
          (by omega) (by omega) (by omega)).imp_right (Or.imp_right fun ⟨r,q,a1,a2,a3,a4,a5⟩ =>
            have ⟨b',e'⟩ := exit_site a5.site
            ⟨b',e',e' ▸ cut_near a1 a2 e a3 a4 a5⟩),fun g e => ?_⟩
      · have := b.gives.2.2.2.2.1
        exact Bool.false_ne_true (this.symm.trans h.2)
      · have := W.donor_mark (by unfold warmup; omega) c.call b g (by omega)
        refine this.imp (fun this => ⟨W.donor_lives (by omega) b (by omega) (by omega) (by omega),?_⟩)
          fun ⟨r,q,a1,a2,a3,a4,a5⟩ =>
            have ⟨b',e'⟩ := exit_site a5.site
            ⟨b',e',e' ▸ cut_near a1 (by omega) e a3 a4 a5⟩
        rwa [Nat.add_assoc] at this
    refine ⟨fun h => b.plain h.2,fun n x y => b.empty (warmup j+n) (by omega) (by omega),?_⟩
    cases dir
    · have e : edge (mate i false) false = i-2 := by simp only [edge,mate,Bool.false_eq_true,ite_false]; ring
      have e' : mate (mate i false) false = i-2 := by simp only [mate,Bool.false_eq_true,ite_false]; ring
      rw [e,e'] at main
      exact .inl ⟨side.mp rfl,main⟩
    · have e' : mate (mate i true) true = i+2 := by simp only [mate,ite_true]; ring
      rw [e'] at main
      exact .inr ⟨fun h => Bool.noConfusion (side.mpr h),main⟩
  waits {i a' b'} x y e all := by
    have r := claim_range (all a' le_rfl y).1
    have := W.waits (b := warmup j+a') (c := warmup j+b') r.1 r.2 (by omega) (by omega) fun n l h => by
      obtain ⟨n,rfl⟩ : ∃ q, n = warmup j+q := ⟨n-warmup j,by omega⟩
      obtain ⟨s,t,g⟩ := all n (by omega) (by omega)
      refine ⟨s,fun h => t ⟨s,h⟩,fun h => g ?_⟩
      have h := sides.mp h
      rw [lev_on s]
      exact ⟨fun q => ⟨(h.1 q).1,lev_le.trans (h.1 q).2⟩,fun q => ⟨(h.2 q).1,lev_le.trans (h.2 q).2⟩⟩
    omega
  falls {i a' b'} x y e all := by
    have r := claim_range (all a' le_rfl y).1
    have := W.falls (b := warmup j+a') (c := warmup j+b') r.1 r.2 (by omega) fun n l h => by
      obtain ⟨n,rfl⟩ : ∃ q, n = warmup j+q := ⟨n-warmup j,by omega⟩
      obtain ⟨s,t,g⟩ := all n (by omega) (by omega)
      exact ⟨s,t.2,side_or.mpr g⟩
    omega

/-- The time after which a real row has settled, in dates. -/
def settling (j : Stage p d) : ℕ := warmup j+(5*highN j.s+Erosion.wearTime (j.s.Q:ℤ) (3200007*highN j.s+4*highN j.s+2)
  (6000*highN j.s+4*highN j.s+2))

end Window
end
end Gacs.Paper.SteadyBirth
