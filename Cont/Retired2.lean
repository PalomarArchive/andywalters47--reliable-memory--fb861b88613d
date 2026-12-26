module

public import Cont.Retired
public import Cont.Runs

/-! **The centre of a retired row is not frozen at the last age, if whole rows are not frozen.** `CrestCold` of `Marked`
is reduced to `Thaw`: the centre of a row which has been whole since the date w₀ is not frozen. The reason: while the row
is whole no member but the centre leaves it (`Window.dead`), and the centre is not born again under the order, so the row
of a standing centre has been whole all the time. `Window.marked'` is `Window.marked` with the weaker condition. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m₀ w₀ T : ℕ}

/-- The centre of a row which has been whole from w₀ on is not frozen, from the date m₀ on. -/
def Thaw (j : Stage p d) (z : ℤ) (a w₀ m₀ N : ℕ) : Prop := ∀ n, m₀ ≤ n → n ≤ N → (∀ i, w₀ ≤ i → i ≤ n → whole j z a i) →
  (j.A.F (j.A.h (pt j z (center j.s)) (date a n))).frozen.val = 0

namespace Window
variable (W : Window j z a N)
include W

/-- No member of a fresh row is in its last two ages. -/
theorem fresh_top (early : highN j.s ≤ m₀) (mN : m₀ ≤ N) (base : Fresh j z a m₀) (k0 : 0 ≤ k) (kQ : k < j.s.Q) :
    (j.A.F (j.A.h (pt j z k) (date a m₀))).age.val+2 < j.s.U := by
  obtain ⟨m',e,c0,cold0,low⟩ := base.before
  subst e
  have Q := (Twelve.stages j.s).1
  have c1 := (base.row (center j.s) (by unfold center; omega) (by unfold center; omega)).1
  have := W.below_step (by unfold center; omega) (by unfold center; omega) early (by omega) c0 c1 cold0 low
  have le := (base.row k k0 kQ).2.2.2
  omega

/-- `Window.marked` with the condition on the centre only at the dates up to which it has stood since m₀. -/
theorem marked' (early : highN j.s ≤ m₀) (base : Fresh j z a m₀)
    (cold : ∀ u, m₀ ≤ u → u < N → (∀ i, m₀ ≤ i → i ≤ u → claim j z (center j.s) (date a i)) →
      (∀ i, m₀ ≤ i → i ≤ u → ∀ k, claim j z k (date a i) → lateOrder j (pt j z k) (date a i)) →
      (j.A.F (j.A.h (pt j z (center j.s)) (date a u))).age.val = j.s.U-1 →
        (j.A.F (j.A.h (pt j z (center j.s)) (date a u))).frozen.val = 0)
    (run : ∀ u, m₀ ≤ u → u < N → (∀ i, m₀ ≤ i → i ≤ u → claim j z (center j.s) (date a i)) →
      (∀ i, m₀ ≤ i → i ≤ u → ∀ k, claim j z k (date a i) → lateOrder j (pt j z k) (date a i)) →
      j.s.U ≤ (j.A.F (j.A.h (pt j z (center j.s)) (date a u))).age.val+2 →
        ∃ dir, ((j.cell (j.A.h (pt j z (center j.s)) (date a u))).2.doomDepth dir).val = healSpan) :
    ∀ n, m₀ ≤ n → n ≤ N → ∀ k, claim j z k (date a n) →
      lateOrder j (pt j z k) (date a n) ∧ ∀ i, m₀ ≤ i → i ≤ n → claim j z k (date a i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro mn nN k c
  obtain ⟨k0,kQ⟩ := claim_span c
  have top (k : ℤ) (k0 : 0 ≤ k) (kQ : k < j.s.Q) :
      (j.A.F (j.A.h (pt j z k) (date a m₀))).frozen.val = 0 ∧
        (j.A.F (j.A.h (pt j z k) (date a m₀))).age.val+2 < j.s.U :=
    ⟨(base.row k k0 kQ).2.2.1,W.fresh_top early (by omega) base k0 kQ⟩
  rcases Nat.eq_or_lt_of_le mn with e|lt
  · subst e
    exact ⟨(base.row k k0 kQ).2.1,fun i x y => by rwa [show i = m₀ by omega]⟩
  obtain ⟨n,rfl⟩ : ∃ n', n = n'+1 := ⟨n-1,by omega⟩
  by_cases old : member j.A (pt j z k) (date a n)
  · have cn : claim j z k (date a n) := W.kept (k := k) (m := n) (n := n+1) (by omega) (by omega) (Nat.le_succ n) nN
      (fun i l h => by
        rcases Nat.lt_or_ge n i with q|q
        · rw [show i = n+1 by omega]; exact c.1
        · rwa [show i = n by omega]) c le_rfl (Nat.le_succ n)
    obtain ⟨lo,since⟩ := ih n (by omega) (by omega) (by omega) k cn
    refine ⟨?_,fun i x y => ?_⟩
    swap
    · rcases Nat.lt_or_ge n i with q|q
      · rwa [show i = n+1 by omega]
      · exact since i x q
    by_cases same : j.A.h (pt j z k) (date a (n+1)) = j.A.h (pt j z k) (date a n)
    · unfold lateOrder member at lo ⊢
      rwa [same]
    have sw := next_date same
    obtain ⟨u,C⟩ := W.call_of (k := k) (n := n) (by omega) (by omega) (by omega) nN sw (.inl old)
    have S := C.spread
    have un := C.lt
    have held : j.A.h (pt j z k) (date a n) = j.A.h (pt j z k) (date a u) := S.2.2.1 n (by omega) (by omega)
    have cu : claim j z k (date a u) := by
      unfold claim member Stage.markAt at cn ⊢
      rwa [held] at cn
    have loU : lateOrder j (pt j z k) (date a u) := by
      unfold lateOrder member at lo ⊢
      rwa [held] at lo
    have F := j.physical (atTime j.A.h (date a u)) (pt j z k) _ C.made
    have res := doom_forth F loU.1 c.1 loU.2.1 loU.2.2 (by
      rcases Nat.lt_or_ge u m₀ with q|q
      · left
        have e : j.A.h (pt j z k) (date a m₀) = j.A.h (pt j z k) (date a u) := S.2.2.1 m₀ (by omega) (by omega)
        have b := top k k0 kQ
        rw [e] at b
        refine ⟨b.1,?_⟩
        have := b.2
        change (j.A.F (j.A.h (pt j z k) (date a u))).age.val ≠ j.s.U-1
        omega
      · right
        refine ⟨fun r adj mt => ?_,?_⟩
        · have site : (j.readControl (pt j z k) (date a u)).side r =
              j.cell (j.A.h (Gap15.near j.A (pt j z k) r) (date a u)) := Chain.siteAt adj
          have kind := mt.that.1
          have addr := mt.next
          change ((j.readControl (pt j z k) (date a u)).side r).2.repair.toActor.toCell.kind = .member at kind
          change ((j.readControl (pt j z k) (date a u)).side r).2.repair.toActor.toCell.addr.val =
            (j.markAt (pt j z k) (date a u)).addr.val + sign r at addr
          rw [site] at kind addr
          rw [cu.2] at addr
          have nb : claim j z (mate k r) (date a u) := by
            rw [near_mate] at kind addr
            refine ⟨kind,addr.trans ?_⟩
            cases r <;> simp only [mate,sign,Bool.false_eq_true,ite_false,ite_true]
            ring
          have l := (ih u (by omega) q (by omega) (mate k r) nb).1.2.2
          change Doom.late ((j.readControl (pt j z k) (date a u)).side r).2.repair.toActor.toCell
          rw [site,near_mate]
          exact l
        · by_cases mid : k = center j.s
          · subst mid
            by_cases top : (j.A.F (j.A.h (pt j z (center j.s)) (date a u))).age.val = j.s.U-1
            · exact .inl (cold u q (by omega) (ih u (by omega) q (by omega) (center j.s) cu).2
              (fun i x y k c => (ih i (by omega) x (by omega) k c).1) top)
            · exact .inr (.inl top)
          · exact .inr (.inr fun e => mid (cu.2.symm.trans e)))
      (by
        rintro (⟨_,r,g,off⟩|⟨_,high,mid,short⟩)
        · have addr := Doom.portPeer (claim_own.mp cu) g.1
          have nb := addr.1
          rw [near_mate] at nb
          have nb := claim_own.mpr nb
          have hot : (j.A.F (j.A.h (pt j z (mate k r)) (date a u))).doomed = true := by
            rcases Nat.lt_or_ge u m₀ with q|q
            · exact base.prior u q.le (by omega) _ (claim_span nb).1 (claim_span nb).2
            · exact (ih u (by omega) q (by omega) (mate k r) nb).1.2.1
          have eq := addr.2
          rw [near_mate] at eq
          exact Bool.false_ne_true (off.symm.trans (eq.trans hot))
        · obtain rfl : k = center j.s := cu.2.symm.trans mid
          rcases Nat.lt_or_ge u m₀ with q|q
          · have e : j.A.h (pt j z (center j.s)) (date a m₀) = j.A.h (pt j z (center j.s)) (date a u) := S.2.2.1 m₀ (by omega) (by omega)
            have b := (top _ k0 kQ).2
            rw [e] at b
            change j.s.U ≤ (j.A.F (j.A.h (pt j z (center j.s)) (date a u))).age.val+2 at high
            omega
          · obtain ⟨dir,full⟩ := run u q (by omega) (ih u (by omega) q (by omega) (center j.s) cu).2
              (fun i x y k c => (ih i (by omega) x (by omega) k c).1) high
            exact short dir full)
    exact ⟨c.1,res.1,res.2⟩
  · exfalso
    obtain ⟨t,dir,R,_,r⟩ := W.grant k0 kQ nN old c
    obtain ⟨lat,mem,free,addr⟩ := donor_of W.fund R.born c.1
    have H : date a 0+j.s.high ≤ date a (n+1) := by
      rw [← high_cast,← date_add]
      exact date_le.mpr (by omega)
    have l0 : date a 0 ≤ t := (lt_of_add_lt_add_right (H.trans_lt R.short)).le
    have fl : ((⌊t⌋₊:ℕ):Time) ≤ t := Nat.floor_le zero_le
    have fu : t < ((⌊t⌋₊+1:ℕ):Time) := by exact_mod_cast Nat.lt_floor_add_one t
    have f0 : a ≤ ⌊t⌋₊ := Nat.le_floor (by simpa [date] using l0)
    have f1 : ⌊t⌋₊ < a+(n+1) := by
      have := fl.trans_lt R.before
      unfold date at this
      exact_mod_cast this
    obtain ⟨i,hi⟩ : ∃ i, ⌊t⌋₊ = a+i := ⟨⌊t⌋₊-a,by omega⟩
    have same (x : ℤ) : j.A.h x t = j.A.h x (date a i) := by
      unfold date
      rw [← hi]
      exact floor_state x t
    rcases Nat.lt_or_ge i m₀ with q|q
    · have before : t ≤ date a m₀ := fu.le.trans (by unfold date; exact_mod_cast (by omega : ⌊t⌋₊+1 ≤ a+m₀))
      have e := r.held (date a m₀) before (date_lt.mpr (by omega))
      have on : (j.A.F (j.A.h (pt j z k) (date a m₀))).kind = .member := (base.row k k0 kQ).1.1
      rw [e,lat] at on
      exact Kind.noConfusion on
    · unfold member at mem
      rw [same] at mem addr
      rw [near_mate] at mem addr
      have nb : claim j z (mate k dir) (date a i) := by
        refine ⟨mem,addr.trans ?_⟩
        have ck : (j.A.F (j.A.h (pt j z k) (date a (n+1)))).addr.val = k := c.2
        rw [ck]
        cases dir <;> simp only [mate,sign,Bool.false_eq_true,ite_false,ite_true]
        ring
      have l := (ih i (by omega) q (by omega) (mate k dir) nb).1
      apply free
      unfold lateOrder member at l ⊢
      rwa [near_mate,same]

/-- **A whole row stays whole while no member retires.** -/
theorem whole_stay (late : 43*highN j.s ≤ w₀) (pm : w₀+highN j.s ≤ m₀) (pre : ∀ i, w₀ ≤ i → i ≤ m₀ → whole j z a i)
    (mn : m₀ ≤ n) (nN : n ≤ N) (stay : ∀ i k u, m₀ ≤ i → i+1 ≤ n → Call j z a k u (i+1) → retires j z k (date a u) → claim j z k (date a (i+1))) :
    ∀ i, w₀ ≤ i → i ≤ n → whole j z a i := by
  induction n, mn using Nat.le_induction with
  | base => exact pre
  | succ n mn ih =>
    have past := ih (by omega) (fun i k u x y => stay i k u x (by omega))
    have two : 2 ≤ j.s.Q := by have := (Twelve.stages j.s).1; omega
    have on (k : ℤ) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (i : ℕ) (pi : w₀ ≤ i) (ii : i ≤ n) : claim j z k (date a i) := by
      rcases lt_or_ge (k+1) (j.s.Q:ℤ) with q|q
      · exact (past i pi ii k k0 (by omega)).1
      · have := (past i pi ii (k-1) (by omega) (by omega)).2.1
        rwa [show k-1+1 = k by ring] at this
    have next (k : ℤ) (k0 : 0 ≤ k) (kQ : k < j.s.Q) : claim j z k (date a (n+1)) := by
      by_contra off
      have cn := on k k0 kQ n (by omega) le_rfl
      have same : j.A.h (pt j z k) (date a (n+1)) ≠ j.A.h (pt j z k) (date a n) := fun e => off (by
        unfold claim member Stage.markAt at cn ⊢
        rwa [e])
      have sw := next_date same
      obtain ⟨u,C⟩ := W.call_of (k := k) (n := n) (by omega) (by omega) (by omega) nN sw (.inl cn.1)
      have S := C.spread
      have un := C.lt
      have held : j.A.h (pt j z k) (date a n) = j.A.h (pt j z k) (date a u) := S.2.2.1 n (by omega) (by omega)
      have cu : claim j z k (date a u) := by
        unfold claim member Stage.markAt at cn ⊢
        rwa [held] at cn
      rcases W.dead k0 kQ nN C cu off with r|⟨dir,inn,nt⟩
      · exact off (stay n k u mn le_rfl C r)
      · apply nt
        have pu : w₀ ≤ u := by omega
        cases dir
        · have k1 : 0 < k := by simpa [SteadyBirth.inner] using inn
          change touch j z a u (k-1)
          exact past u pu (by omega) (k-1) (by omega) (by omega)
        · have k1 : k < (j.s.Q:ℤ)-1 := by simpa [SteadyBirth.inner] using inn
          change touch j z a u k
          exact past u pu (by omega) k k0 k1
    intro i pi ii
    rcases Nat.lt_or_ge n i with q|q
    · obtain rfl : i = n+1 := by omega
      intro k k0 kQ
      refine ⟨next k k0 (by omega),next (k+1) (by omega) (by omega),?_⟩
      refine W.contact_lasts k0 (by omega) late pi nN (fun x px xn => ?_) (fun x px xn => ?_)
        (pre w₀ le_rfl (by omega) k k0 kQ).2.2
      · rcases Nat.lt_or_ge n x with h|h
        · rw [show x = n+1 by omega]; exact next k k0 (by omega)
        · exact on k k0 (by omega) x px h
      · rcases Nat.lt_or_ge n x with h|h
        · rw [show x = n+1 by omega]; exact next (k+1) (by omega) (by omega)
        · exact on (k+1) (by omega) (by omega) x px h
    · exact past i pi q

/-- **A whole row stays whole while its exit sites stand.** -/
theorem whole_run (late : 43*highN j.s ≤ w₀) (pm : w₀+highN j.s ≤ m₀) (pre : ∀ i, w₀ ≤ i → i ≤ m₀ → whole j z a i)
    (mn : m₀ ≤ n) (nN : n ≤ N) (mid : ∀ i, m₀ ≤ i → i ≤ n → ∀ b, claim j z (exitSite j b) (date a i)) :
    ∀ i, w₀ ≤ i → i ≤ n → whole j z a i := W.whole_stay late pm pre mn nN fun i k u x y _ r => by
  obtain ⟨b,rfl⟩ := exit_site r.site
  exact mid (i+1) (by omega) y b

/-- **A whole row under the order stays whole while its centre stands.** The other exit site needs a partner at age 0. -/
theorem whole_marked (late : 43*highN j.s ≤ w₀) (pm : w₀+highN j.s ≤ m₀) (pre : ∀ i, w₀ ≤ i → i ≤ m₀ → whole j z a i)
    (mn : m₀ ≤ n) (nN : n ≤ N) (mid : ∀ i, m₀ ≤ i → i ≤ n → claim j z (center j.s) (date a i))
    (low : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → (j.A.F (j.A.h (pt j z k) (date a m₀))).age.val ≠ j.s.U-1)
    (all : ∀ i, m₀ ≤ i → i < n → ∀ k, claim j z k (date a i) → lateOrder j (pt j z k) (date a i)) :
    ∀ i, w₀ ≤ i → i ≤ n → whole j z a i := W.whole_stay late pm pre mn nN fun i k u x y C r => by
  have S := C.spread
  have un := C.lt
  rcases r.2.1.2.2.2.2.2.2 r.1.1 r.2.2 with h|⟨_,_,_,dir,mt,_⟩
  · have e : k = center j.s := r.1.2.symm.trans h
    exact e ▸ mid (i+1) (by omega) y
  exfalso
  rcases Nat.lt_or_ge u m₀ with q|q
  · have e : j.A.h (pt j z k) (date a m₀) = j.A.h (pt j z k) (date a u) := S.2.2.1 m₀ (by omega) (by omega)
    apply low k (claim_span r.1).1 (claim_span r.1).2
    rw [e]
    exact r.2.1.1
  have site : (j.readControl (pt j z k) (date a u)).side dir =
      j.cell (j.A.h (Gap15.near j.A (pt j z k) dir) (date a u)) := Chain.siteAt mt.1
  have zero := mt.2.2
  have kind := mt.2.1.that.1
  have addr := mt.2.1.next
  change ((j.readControl (pt j z k) (date a u)).side dir).2.repair.toActor.toCell.age.val = 0 at zero
  change ((j.readControl (pt j z k) (date a u)).side dir).2.repair.toActor.toCell.kind = .member at kind
  change ((j.readControl (pt j z k) (date a u)).side dir).2.repair.toActor.toCell.addr.val =
    (j.markAt (pt j z k) (date a u)).addr.val + sign dir at addr
  rw [site,near_mate] at zero kind addr
  rw [r.1.2] at addr
  have nb : claim j z (mate k dir) (date a u) := by
    refine ⟨kind,addr.trans ?_⟩
    cases dir <;> simp only [mate,sign,Bool.false_eq_true,ite_false,ite_true]
    ring
  have l := (all u q (by omega) (mate k dir) nb).2.2
  change j.s.U-2*j.s.Q < (j.A.F (j.A.h (pt j z (mate k dir)) (date a u))).age.val at l
  change (j.A.F (j.A.h (pt j z (mate k dir)) (date a u))).age.val = 0 at zero
  omega

/-- **After a fresh date every claim is an old one and is under the order**, if whole rows are not frozen. -/
theorem ordered (early : highN j.s ≤ m₀) (base : Fresh j z a m₀) (size : 1000 ≤ j.s.Q) (late : 43*highN j.s ≤ w₀) (pm : w₀+highN j.s ≤ m₀)
    (pre : ∀ i, w₀ ≤ i → i ≤ m₀ → whole j z a i) (thaw : Thaw j z a w₀ m₀ N) :
    ∀ n, m₀ ≤ n → n ≤ N → ∀ k, claim j z k (date a n) →
      lateOrder j (pt j z k) (date a n) ∧ ∀ i, m₀ ≤ i → i ≤ n → claim j z k (date a i) :=
  W.marked' early base (fun u mu uN mid all _ => thaw u mu uN.le (W.whole_marked late pm pre mu uN.le mid (fun k k0 kQ => by
      have := W.fresh_top early (by omega) base k0 kQ
      change (j.A.F (j.A.h (pt j z k) (date a m₀))).age.val ≠ _
      omega)
    fun i x y => all i x y.le)) fun u mu uN mid all old =>
    W.centre_run early base size mu uN.le (fun i x y => by
      have w := W.whole_marked late pm pre mu uN.le mid (fun k k0 kQ => by
      have := W.fresh_top early (by omega) base k0 kQ
      change (j.A.F (j.A.h (pt j z k) (date a m₀))).age.val ≠ _
      omega) (fun i x y => all i x y.le) i (by omega) y
      exact ⟨w,fun k k0 kQ => all i x y k (whole.claims w k0 kQ)⟩) old

/-- A whole row after a fresh date is the old row, still under the order. -/
theorem stuck' (early : highN j.s ≤ m₀) (base : Fresh j z a m₀) (size : 1000 ≤ j.s.Q) (late : 43*highN j.s ≤ w₀) (pm : w₀+highN j.s ≤ m₀)
    (pre : ∀ i, w₀ ≤ i → i ≤ m₀ → whole j z a i) (thaw : Thaw j z a w₀ m₀ N) (mn : m₀ ≤ n) (nN : n ≤ N)
    (all : whole j z a n) : Stuck j z a m₀ n := by
  have two : 2 ≤ j.s.Q := by have := (Twelve.stages j.s).1; omega
  intro i mi ie k k0 kQ
  have on : claim j z k (date a n) := by
    rcases lt_or_ge (k+1) (j.s.Q:ℤ) with q|q
    · exact (all k k0 (by omega)).1
    · have := (all (k-1) (by omega) (by omega)).2.1
      rwa [show k-1+1 = k by ring] at this
  have ci := (W.ordered early base size late pm pre thaw n mn nN k on).2 i mi ie
  exact ⟨ci,(W.ordered early base size late pm pre thaw i mi (by omega) k ci).1⟩

end Window

end
end Gacs.Paper.SteadyBirth
