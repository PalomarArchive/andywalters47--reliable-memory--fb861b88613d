module

public import Cont.Goneconv
public import Cont.Turnstand
public import Cont.Oldgone

/-! **The word of a conversion which is not a germ's.** The arm at the last age belongs to the row on its side: a channel cell cannot be
that old late in a clean strip, so it is a growth cell. An arm from the left is always tame. For an arm from the right this is the
hypothesis `tame`. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z k : ℤ} {lo lo' : Time} {a N h : ℕ}

/-- The row beside z on the side from which an arm to the right (D) or to the left enters z. -/
def besideRow {p : Design} {d : ℝ} (j : Stage p d) (z : ℤ) (D : Bool) : ℤ := pt j z (-(sign D*j.s.Q))

theorem besideRow_eq {p : Design} {d : ℝ} (j : Stage p d) (z : ℤ) (D : Bool) : z = pt j (besideRow j z D) (sign D*j.s.Q) := by
  unfold besideRow pt; ring

/-- The address of an aimed arm cell which is no germ cell. -/
theorem aimed.side {p : Design} {d : ℝ} {j : Stage p d} {t : Time} (on : aimed j z k t) (ng : ¬seedAt j (pt j z k) t) :
    ∃ D : Bool, rawAt j (pt j z k) t = k+sign D*j.s.Q := by
  have law := j.legal_read (pt j z k) t
  change Twelve.legal (atCell j.A ⟨pt j z k,t⟩).toHead at law
  have m1 : (atCell j.A ⟨pt j z k,t⟩).kind.live := on.1.1
  have m2 : (atCell j.A ⟨pt j z k,t⟩).kind ≠ .member := on.1.2
  have m3 : (atCell j.A ⟨pt j z k,t⟩).kind ≠ .germ := ng
  have idx := on.2
  have s2 := Int.emod_add_mul_ediv (rawAt j (pt j z k) t) (j.s.Q:ℤ)
  rw [idx] at s2
  have q0 : (0:ℤ) < j.s.Q := by have := (stages j.s).1; omega
  have rk0 := Int.emod_nonneg (rawAt j (pt j z k) t) q0.ne'
  have rkQ := Int.emod_lt_of_pos (rawAt j (pt j z k) t) q0
  rw [idx] at rk0 rkQ
  have main (D : Bool) (us : usual j.s (rawAt j (pt j z k) t)) (ar : Twelve.arm j.s D (rawAt j (pt j z k) t)) :
      ∃ D : Bool, rawAt j (pt j z k) t = k+sign D*j.s.Q := by
    refine ⟨D,?_⟩
    obtain ⟨u1,u2⟩ := us
    generalize hq : rawAt j (pt j z k) t/(j.s.Q:ℤ) = q at s2
    cases D
    · simp only [Twelve.arm,Bool.false_eq_true,ite_false] at ar
      have : q = -1 := by nlinarith
      subst this
      simp only [sign,Bool.false_eq_true,ite_false]
      linarith
    · simp only [Twelve.arm,ite_true] at ar
      have : q = 1 := by nlinarith
      subst this
      simp only [sign,ite_true]
      linarith
  cases gk : (atCell j.A ⟨pt j z k,t⟩).kind with
  | vac => exact (m1.1 gk).elim
  | latent => exact (m1.2 gk).elim
  | germ => exact (m3 gk).elim
  | member => exact (m2 gk).elim
  | channel s =>
    simp only [Twelve.legal,gk] at law
    exact main s law.1 law.2.1
  | growth s =>
    simp only [Twelve.legal,gk] at law
    exact main s law.1 law.2

/-- The size of the first part of a strip. -/
theorem bare_size {p : Design} {d : ℝ} {j : Stage p d} (F : funded j.s) (wide : 160000000000000000 ≤ j.s.Q) :
    bareN j ≤ 1460000000000000*(j.s.Q*highN j.s) := by
  have one : 160000000000000000*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ wide
  have e0 : bareN j = calmN j+2*spanN j := rfl
  have e01 : calmN j = burst j+10*highN j.s+j.s.Q*(266*highN j.s)+warmup j+Window.seekN j+2830*highN j.s+roundM j (11000000000000*j.s.Q) := rfl
  have e02 : spanN j = 1800000000000*(j.s.Q*highN j.s) := rfl
  have e03 : burst j = 533*(j.s.Q*highN j.s)+267*highN j.s := rfl
  have e04 : warmup j = 50*highN j.s := rfl
  have e05 : Window.seekN j = 98000000000*(j.s.Q*highN j.s) := rfl
  have e06 : j.s.Q*(266*highN j.s) = 266*(j.s.Q*highN j.s) := by ring
  have e1 : roundM j (11000000000000*j.s.Q) = 2819*highN j.s+passM j (11000000000000*j.s.Q+j.s.Q)+(cutN j+mendN j) := rfl
  have e2 : passM j (11000000000000*j.s.Q+j.s.Q) = 1452000000001005*(j.s.Q*highN j.s)+138*highN j.s := by unfold passM topM; ring
  have e3 : cutN j = 1000000000*(j.s.Q*highN j.s) := rfl
  have e4 : mendN j = 5*(8151000000000*highN j.s)+2*passN j := rfl
  have e5 : passN j = topN j+(j.s.Q+1)*(136*highN j.s) := rfl
  have e6 : (j.s.Q+1)*(136*highN j.s) = 136*(j.s.Q*highN j.s)+136*highN j.s := by ring
  have g := grow_place F
  have big := big_age F
  have e7 : topN j ≤ (1742400000869*j.s.Q+2)*highN j.s := by
    unfold topN
    exact Nat.mul_le_mul_right _ (by omega)
  have e8 : (1742400000869*j.s.Q+2)*highN j.s = 1742400000869*(j.s.Q*highN j.s)+2*highN j.s := by ring
  omega

/-- What the word of a conversion needs from the rows beside z. -/
structure Flanked (j : Stage (Assembly.receiver.design g) g.val) (z : ℤ) (a N : ℕ) (lo lo' : Time) : Prop where
  row : ∀ D, Clean j (besideRow j z D) a N
  arms : ∀ D, armSites j (besideRow j z D) a N
  rim : ∀ D, j.rimClear (besideRow j z D) lo (date a N)
  low : lo+j.s.high < date a 0
  dry : dryRow j z lo' (date a N)
  back : lo'+attribSpan j.s+400*j.s.high ≤ date a 0
  warm : 2*j.s.high ≤ lo'
  order : ∀ D, Order j z a N D
  near : ∀ z', z' ≠ z → |z'-z| < (j.s.Q:ℤ)*j.s.B → Clean j z' a N
  tame : ∀ h, hot j z a h → 1000*(j.s.Q*highN j.s) ≤ h → h+600*(j.s.Q*highN j.s) ≤ N →
    Tame j z (a+(h-1000*(j.s.Q*highN j.s))) (1600*(j.s.Q*highN j.s)) false

/-- **A conversion of growth cells has a word.** -/
theorem Flanked.word (F : Flanked g j z a N lo lo') (C : Clean j z a N) (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q)
    (late : convN j ≤ h) (hN : h+600*(j.s.Q*highN j.s) ≤ N) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (on : aimed j z k (date a h))
    (last : ageOf j (pt j z k) (date a h) = j.s.U-1) (ng : ¬seedAt j (pt j z k) (date a h)) : wordAt g j z a h := by
  obtain ⟨D,ad⟩ := on.side ng
  obtain ⟨X,hX⟩ : ∃ X, X = j.s.Q*highN j.s := ⟨_,rfl⟩
  have H1 : 1 ≤ highN j.s := (low_pos j.s).trans_le (low_high j.s)
  have Q1 := (stages j.s).1
  have cN : convN j = bareN j+1000*X := by unfold convN; rw [hX]
  rw [← hX] at hN
  obtain ⟨r,hr⟩ : ∃ r, h = r+convN j := ⟨h-convN j,by omega⟩
  obtain ⟨L,hL⟩ : ∃ L, L = convN j+600*X := ⟨_,rfl⟩
  have rL : r+L ≤ N := by omega
  have e (i : ℕ) : date (a+r) i = date a (r+i) := date_shift ..
  have top : date (a+r) L ≤ date a N := by rw [e]; exact date_le.mpr rL
  have base : date a 0 ≤ date (a+r) 0 := by rw [e]; exact date_le.mpr (by omega)
  have eh : date (a+r) (convN j) = date a h := by rw [e,hr]
  have hotH : hot j z a h := ⟨k,k0,kQ,on,last⟩
  have size : L ≤ 5000000000000000*(j.s.Q*lowN j.s) := by
    have rt := Nat.mul_le_mul_left j.s.Q (ratio j.s)
    have r1 : j.s.Q*(402*highN j.s) = 402*X := by rw [hX]; ring
    have r2 : j.s.Q*(403*lowN j.s) = 403*(j.s.Q*lowN j.s) := by ring
    rw [r1,r2] at rt
    have b1 := bare_size C.fund wide
    rw [← hX] at b1
    omega
  have T : Tame j z ((a+r)+bareN j) (L-bareN j) D := by
    cases D with
    | true => exact tame_left
    | false =>
      have t := F.tame h hotH (by rw [← hX]; omega) (by rw [← hX]; exact hN)
      rw [← hX] at t
      rwa [show (a+r)+bareN j = a+(h-1000*X) by omega,show L-bareN j = 1600*X by omega]
  have A' : armSites j (besideRow j z D) (a+r) L := fun b k kQ => site_trunc ((F.arms D).shift (r := r) (by omega) b k kQ) (by omega)
  have O' : Order j z (a+r) L D := (F.order D).part rL
  obtain ⟨c,c1,c2,cap,pres⟩ := ((F.row D).part rL).hot_present A' (fun x r v l h => (F.rim D) x r v l (h.trans top))
    (F.low.trans_le base) K wide (besideRow_eq j z D) T (h := convN j) (by rw [← hX]; omega) (C.part rL)
    (fun y hy t t1 t2 => F.dry y hy t t1 (t2.trans top)) (F.back.trans base) F.warm size O' (by rw [← hX]; omega) (by rw [← hX]; omega)
    (fun z' ne near => (F.near z' ne near).part rL) k0 kQ (by rw [eh]; exact on.1) (by rw [eh]; exact ng) (by rw [eh]; exact ad)
    (by rw [eh]; exact last)
  refine ⟨c,by rw [← eh]; exact c1,?_,cap,pres⟩
  rw [e] at c2
  exact c2.trans (date_le.mpr (by omega))

end
end Gacs.Paper.SteadyBirth
