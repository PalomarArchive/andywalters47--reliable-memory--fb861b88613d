module

public import Cont.Drift
public import Cont.Rollover

/-! **The ages of a row after its centre is lost.** Every claim of the row is LOW (its age is at most its distance from the middle, plus a
small lift which grows by one per lag) or HIGH (in the last R ages of the period); a healed cell copies its donor, a frozen cell moves
between its neighbours. The new centre, when it is high, does not carry the retire bit. So it is not retired again. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

section step
variable {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s}

/-- **One call of a member in the band.** -/
theorem band_step (f : Follows i z) (m : i.center.2.kind = .member) (m' : z.kind = .member) 
    (unit : |Fourteen.offset (cells i).center.age z.core.val.age| ≤ 1) {b R : ℕ} (fit : 2*(b+1)+2*R+4 < s.U)
    (R1 : 1 ≤ R) (R3 : R < 3*s.Q)
    (nb : ∀ r, i.adjacent r → Matched (cells i).center ((cells i).side r) r →
      ((cells i).side r).age.val ≤ b+1 ∨ s.U ≤ ((cells i).side r).age.val+R)
    (own : (cells i).center.age.val ≤ b ∨ s.U ≤ (cells i).center.age.val+R) :
    (z.core.val.age.val ≤ b+1 ∨ s.U ≤ z.core.val.age.val+R) ∧
      ((s.U ≤ (cells i).center.age.val+R → (cells i).center.doomed = false) → s.U ≤ z.core.val.age.val+R → z.core.val.doomed = false) := by
  have top := (cells i).center.age.isLt
  have top' := z.core.val.age.isLt
  have near₀ := near_age unit
  have ages : z.core.val.age.val ≤ b+1 ∨ s.U ≤ z.core.val.age.val+R := by
    by_cases ice : (cells i).center.frozen.val = 0
    · have := cold_step f m m' ice
      omega
    · have := frozen_step f m m' ice (B := b+1) (R := R) (by omega) R1 nb (by omega)
      omega
  refine ⟨ages,fun calm high => ?_⟩
  have live : i.center.2.kind.live := by rw [m]; trivial
  have next : z.kind.live := by rw [m']; trivial
  have eq := f.head next.1
  rcases (f.survivor live next).2 with ⟨_,e⟩|⟨_,_,e⟩
  swap
  · rw [e] at eq
    have : z.core.val.age.val = 0 := congrArg (fun h => h.age.val) eq
    omega
  rw [e] at eq
  have dd : z.core.val.doomed = if Control.decision i then i.center.2.result.doomed else headDoom i := congrArg Head.doomed eq
  have shape : s.U = s.stop+4*s.Q := rfl
  rcases own with lo|hi
  · have zero : (cells i).center.age.val = 0 := by omega
    have no : ¬Control.decision i := fun d => by have := d.1; have := (stages s); omega
    rw [dd,ite_eq_right no,headDoom_zero i m zero]
  · have no : ¬Control.decision i := by
      intro d
      have e := d.1
      unfold Level.stop Level.growing at shape
      omega
    rw [dd,ite_eq_right no]
    refine headDoom_false i ?_
    rw [end_retained i (by omega)]
    exact calm hi

end step

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m u w b g R : ℕ}

/-- The retire bit of a pitch. -/
def rowBit (j : Stage p d) (z : ℤ) (a : ℕ) (k : ℤ) (n : ℕ) : Bool := (j.A.F (j.A.h (pt j z k) (date a n))).doomed

/-- A newborn has the age of its donor, and it is marked only if its donor is. -/
theorem born_copy {x : ℤ} {dir : Bool} {u t : Time} (f : funded j.s) (h : Ingress j.A x u t dir) (m : member j.A x t) :
    (j.A.F (j.A.h x t)).age.val = (j.A.F (j.A.h (near j.A x dir) u)).age.val ∧
      ((j.A.F (j.A.h x t)).doomed = true → (j.A.F (j.A.h (near j.A x dir) u)).doomed = true) := by
  have give := (h.issued m (j.protocol f).heal).2.2.1.2.2.2.2.2.1
  have site := donorSite h
  obtain ⟨caller,ex⟩ : ∃ caller, explains (Gap15.seen j.A x u) (atCell j.A ⟨x,t⟩) caller dir := by
    rcases h.2.1 with ⟨_,g⟩|⟨_,g⟩ <;> exact ⟨_,g⟩
  have eq := ex.2.2.2.2
  have pos : (Gap15.seen j.A x u).side dir = j.A.F (j.A.h (near j.A x dir) u) := congrArg j.A.F site
  have dd := congrArg (fun c : Cell j.s => c.toHead.doomed) eq
  have aa := congrArg (fun c : Cell j.s => c.toHead.age.val) eq
  rw [pos] at dd aa
  exact ⟨aa,fun on => animate_marked _ _ (dd.symm.trans on)⟩

/-- **A new claim on the dates.** It copies a claim beside it, at the read, which is not under a late order. -/
theorem Window.newborn (W : Window j z a N) (early : highN j.s ≤ n+1) (nN : n+1 ≤ N) (k0 : 0 ≤ k) (kQ : k < j.s.Q)
    (old : ¬member j.A (pt j z k) (date a n)) (new : claim j z k (date a (n+1))) :
    ∃ u dir, u+lagN j.s ≤ n+1 ∧ n+1 ≤ u+highN j.s ∧ claim j z (mate k dir) (date a u) ∧
      rowAge j z a k (n+1) = rowAge j z a (mate k dir) u ∧ (rowBit j z a k (n+1) = true → rowBit j z a (mate k dir) u = true) ∧
      ¬(rowBit j z a (mate k dir) u = true ∧ j.s.U-2*j.s.Q < rowAge j z a (mate k dir) u) := by
  have sw := next_date (j := j) (z := z) (k := k) (a := a) (n := n) (fun e => old (by
    unfold member; rw [←e]; exact new.1))
  obtain ⟨u,C⟩ := W.call_of (k := k) (n := n) (by omega) (by omega) early nN sw (.inr new.1)
  have S := C.spread
  obtain ⟨t,r,e⟩ := C.read
  obtain ⟨dir,G⟩ := W.grant_at k0 kQ nN old new r
  obtain ⟨_,mem,free,addr⟩ := donor_of W.fund G.born new.1
  have cp := born_copy W.fund G.born new.1
  have same (x : ℤ) : j.A.h x t = j.A.h x (date a u) := congrFun e x
  unfold lateOrder member at free
  unfold member at mem
  rw [near_mate,same] at mem free addr cp
  refine ⟨u,dir,S.1,S.2.1,⟨mem,addr.trans ?_⟩,cp.1,cp.2,fun h => free ⟨mem,h.1,h.2⟩⟩
  have ck : (j.A.F (j.A.h (pt j z k) (date a (n+1)))).addr.val = k := new.2
  rw [ck]
  cases dir <;> simp only [mate,sign,Bool.false_eq_true,ite_false,ite_true]
  ring

/-- All claims are low, with the lift g, or in the last R ages. -/
def banded (j : Stage p d) (z : ℤ) (a g R n : ℕ) : Prop := ∀ k, claim j z k (date a n) →
  (rowAge j z a k n:ℤ) ≤ |k-center j.s|+g ∨ j.s.U ≤ rowAge j z a k n+R

/-- The site e is not marked in the last R ages. -/
def spared (j : Stage p d) (z e : ℤ) (a R n : ℕ) : Prop := claim j z e (date a n) →
  j.s.U ≤ rowAge j z a e n+R → rowBit j z a e n = false

/-- One call of a claim in the band. -/
theorem band_call (k0 : 0 ≤ k) (kQ : k < j.s.Q) (C : Call j z a k u w)
    (c0 : claim j z k (date a u)) (c1 : claim j z k (date a w)) (fit : 2*(j.s.Q+g+1)+2*R+4 < j.s.U) (R1 : 1 ≤ R) (R3 : R < 3*j.s.Q)
    (B : banded j z a g R u) :
    ((rowAge j z a k w:ℤ) ≤ |k-center j.s|+(g+1:ℕ) ∨ j.s.U ≤ rowAge j z a k w+R) ∧
      ((j.s.U ≤ rowAge j z a k u+R → rowBit j z a k u = false) → j.s.U ≤ rowAge j z a k w+R → rowBit j z a k w = false) := by
  have F := j.physical (atTime j.A.h (date a u)) (pt j z k) _ C.made
  have two := two_le j
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  have hk := abs_cases (k-center j.s)
  obtain ⟨b,hb⟩ : ∃ b : ℕ, (b:ℤ) = |k-center j.s|+g := ⟨(|k-center j.s|+g).toNat,by omega⟩
  have own := B k c0
  have st := band_step F c0.1 c1.1 (j.unit_on F c0.1 c1.1) (b := b) (R := R) (by
      change 2*(b+1)+2*R+4 < j.s.U
      omega) R1 R3 (fun r adj mt => by
    have site : (j.readControl (pt j z k) (date a u)).side r =
        j.cell (j.A.h (Gap15.near j.A (pt j z k) r) (date a u)) := Chain.siteAt adj
    have kind := mt.that.1
    have addr := mt.next
    change ((j.readControl (pt j z k) (date a u)).side r).2.repair.toActor.toCell.kind = .member at kind
    change ((j.readControl (pt j z k) (date a u)).side r).2.repair.toActor.toCell.addr.val =
      (j.markAt (pt j z k) (date a u)).addr.val + sign r at addr
    rw [site] at kind addr
    rw [c0.2] at addr
    rw [near_mate] at kind addr
    have nb : claim j z (mate k r) (date a u) := by
      refine ⟨kind,addr.trans ?_⟩
      cases r <;> simp only [mate,sign,Bool.false_eq_true,ite_false,ite_true]
      ring
    have l := B _ nb
    change ((j.readControl (pt j z k) (date a u)).side r).2.repair.toActor.toCell.age.val ≤ b+1 ∨
      j.s.U ≤ ((j.readControl (pt j z k) (date a u)).side r).2.repair.toActor.toCell.age.val+R
    rw [site,near_mate]
    change rowAge j z a (mate k r) u ≤ b+1 ∨ j.s.U ≤ rowAge j z a (mate k r) u+R
    have hm := abs_cases (mate k r-center j.s)
    unfold mate at hm l ⊢
    cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hm l ⊢ <;> omega)
    (by change rowAge j z a k u ≤ b ∨ j.s.U ≤ rowAge j z a k u+R; omega)
  change (rowAge j z a k w ≤ b+1 ∨ j.s.U ≤ rowAge j z a k w+R) ∧ _ at st
  refine ⟨?_,st.2⟩
  have := st.1
  push_cast
  omega

/-- The lift at the date n: one more per lag, from the date s on. -/
def liftN (j : Stage p d) (g s n : ℕ) : ℕ := g+(n-s)/lagN j.s

theorem lift_step {s : ℕ} (su : s ≤ u) (l : u+lagN j.s ≤ w) : liftN j g s u+1 ≤ liftN j g s w := by
  have pos := lag_pos j.s
  unfold liftN
  have : (u-s)/lagN j.s+1 ≤ (w-s)/lagN j.s := by
    rw [← Nat.add_div_right _ pos]
    exact Nat.div_le_div_right (by omega)
  omega

theorem banded.mono {g' : ℕ} (B : banded j z a g R n) (le : g ≤ g') : banded j z a g' R n := fun k c => (B k c).imp (fun h => by omega) id

/-- **A row in the band stays in the band**, with a slow lift. -/
theorem Window.band_on (W : Window j z a N) {s : ℕ} (early : highN j.s ≤ s) (sb : s+highN j.s ≤ b)
    (pre : ∀ i, s ≤ i → i < b → banded j z a g R i)
    (R1 : 1 ≤ R) (R2 : R < 2*j.s.Q) (fit : 2*(j.s.Q+liftN j g s N+1)+2*R+4 < j.s.U) :
    ∀ n, s ≤ n → n ≤ N → banded j z a (liftN j g s n) R n := by
  have H := highN_pos j
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro sn nN
  rcases Nat.lt_or_ge n b with nb|nb
  · exact (pre n sn nb).mono (Nat.le_add_right _ _)
  obtain ⟨n,rfl⟩ : ∃ n', n = n'+1 := ⟨n-1,by omega⟩
  intro k c
  obtain ⟨k0,kQ⟩ := claim_span c
  have now := ih n (by omega) (by omega) (by omega)
  have small (u : ℕ) (uN : u ≤ N) : liftN j g s u ≤ liftN j g s N := Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _
  by_cases old : member j.A (pt j z k) (date a n)
  · have cn : claim j z k (date a n) := W.kept (k := k) (m := n) (n := n+1) (by omega) (by omega) (Nat.le_succ n) nN
      (fun i l h => by
        rcases Nat.lt_or_ge n i with q|q
        · rw [show i = n+1 by omega]; exact c.1
        · rwa [show i = n by omega]) c le_rfl (Nat.le_succ n)
    by_cases same : j.A.h (pt j z k) (date a (n+1)) = j.A.h (pt j z k) (date a n)
    · have e1 : rowAge j z a k (n+1) = rowAge j z a k n := by unfold rowAge; rw [same]
      rw [e1]
      exact (now.mono (Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _)) k cn
    obtain ⟨u,C⟩ := W.call_of (k := k) (n := n) (by omega) (by omega) (by omega) nN (next_date same) (.inl old)
    have S := C.spread
    have un := C.lt
    have held : j.A.h (pt j z k) (date a n) = j.A.h (pt j z k) (date a u) := S.2.2.1 n (by omega) (by omega)
    have cu : claim j z k (date a u) := by
      unfold claim member Stage.markAt at cn ⊢
      rwa [held] at cn
    have G := band_call k0 kQ C cu c (g := liftN j g s u) (by have := small u (by omega); omega) R1 (by omega)
      (ih u (by omega) (by omega) (by omega))
    have up := lift_step (j := j) (g := g) (show s ≤ u by omega) S.1
    exact G.1.imp (fun h => by push_cast at h; omega) id
  · obtain ⟨u,dir,l1,l2,cu,e1,_,_⟩ := W.newborn (by omega) nN k0 kQ old c
    have lg := lag_pos j.s
    have G := (ih u (by omega) (by omega) (by omega)) _ cu
    have up := lift_step (j := j) (g := g) (show s ≤ u by omega) l1
    rw [e1]
    have hk := abs_cases (k-center j.s)
    have hm := abs_cases (mate k dir-center j.s)
    have near₀ : |mate k dir-center j.s| ≤ |k-center j.s|+1 := by
      unfold mate at hm ⊢
      cases dir <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hm ⊢ <;> omega
    exact G.imp (fun h => by omega) id

/-- A spared site is spared at the next date, if the row is in the band. -/
theorem Window.spared_step (W : Window j z a N) {e : ℤ} (early : highN j.s ≤ n+1) (nN : n+1 ≤ N)
    (band : ∀ i, n+1 ≤ i+highN j.s → i ≤ n → banded j z a g R i) (now : spared j z e a R n)
    (R1 : 1 ≤ R) (R2 : R < 2*j.s.Q) (fit : 2*(j.s.Q+g+1)+2*R+4 < j.s.U) : spared j z e a R (n+1) := by
  have H := highN_pos j
  intro c high
  obtain ⟨k0,kQ⟩ := claim_span c
  by_cases old : member j.A (pt j z e) (date a n)
  · have cn : claim j z e (date a n) := W.kept (k := e) (m := n) (n := n+1) (by omega) (by omega) (Nat.le_succ n) nN
      (fun i l h => by
        rcases Nat.lt_or_ge n i with q|q
        · rw [show i = n+1 by omega]; exact c.1
        · rwa [show i = n by omega]) c le_rfl (Nat.le_succ n)
    by_cases same : j.A.h (pt j z e) (date a (n+1)) = j.A.h (pt j z e) (date a n)
    · have e1 : rowAge j z a e (n+1) = rowAge j z a e n := by unfold rowAge; rw [same]
      have e2 : rowBit j z a e (n+1) = rowBit j z a e n := by unfold rowBit; rw [same]
      rw [e2]
      exact now cn (e1 ▸ high)
    obtain ⟨u,C⟩ := W.call_of (k := e) (n := n) (by omega) (by omega) (by omega) nN (next_date same) (.inl old)
    have S := C.spread
    have un := C.lt
    have held : j.A.h (pt j z e) (date a n) = j.A.h (pt j z e) (date a u) := S.2.2.1 n (by omega) (by omega)
    have cu : claim j z e (date a u) := by
      unfold claim member Stage.markAt at cn ⊢
      rwa [held] at cn
    have e1 : rowAge j z a e n = rowAge j z a e u := by unfold rowAge; rw [held]
    have e2 : rowBit j z a e n = rowBit j z a e u := by unfold rowBit; rw [held]
    exact (band_call k0 kQ C cu c fit R1 (by omega) (band u (by omega) (by omega))).2 (fun h' => by
      rw [← e2]
      exact now cn (e1 ▸ h')) high
  · obtain ⟨u,dir,_,_,_,e1,e2,free⟩ := W.newborn (by omega) nN k0 kQ old c
    rw [e1] at high
    exact Bool.eq_false_iff.mpr fun q => free ⟨e2 q,by omega⟩

/-- **A spared site stays spared while the row is in the band.** At the first date there is no member on it, or it was spared before. -/
theorem Window.spared_on (W : Window j z a N) {e : ℤ} (early : highN j.s ≤ b)
    (band : ∀ i, b ≤ i+highN j.s → i ≤ N → banded j z a g R i) (first : ¬claim j z e (date a b) ∨ spared j z e a R (b-1))
    (R1 : 1 ≤ R) (R2 : R < 2*j.s.Q) (fit : 2*(j.s.Q+g+1)+2*R+4 < j.s.U) :
    ∀ n, b ≤ n → n ≤ N → spared j z e a R n := by
  have H := highN_pos j
  intro n bn
  induction n, bn using Nat.le_induction with
  | base =>
    intro nN
    rcases first with no|sp
    · exact fun c => (no c).elim
    · obtain ⟨b,rfl⟩ : ∃ q, b = q+1 := ⟨b-1,by omega⟩
      exact W.spared_step early nN (fun i x y => band i x (by omega)) sp R1 R2 fit
  | succ n bn ih =>
    intro nN
    exact W.spared_step (by omega) nN (fun i x y => band i (by omega) (by omega)) (ih (by omega)) R1 R2 fit

/-- **So a spared site is not retired.** -/
theorem spared.stays {e : ℤ} (h : spared j z e a R n) (R1 : 1 ≤ R) : ¬retires j z e (date a n) := fun r => by
  have := h r.1 (by
    have : rowAge j z a e n = j.s.U-1 := r.2.1.1
    omega)
  exact Bool.false_ne_true (this.symm.trans r.2.2)

end
end Gacs.Paper.SteadyBirth
