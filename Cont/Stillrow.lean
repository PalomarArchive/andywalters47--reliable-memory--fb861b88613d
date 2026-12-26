module

public import Cont.Tidy
public import Cont.Cleared

/-! **No row beyond the target asks for a member on its side.** On dry ground, late enough, each base z less than a body and one pitch from
the target is full, whole, or retiring (`Dryzone.tidy`). A member inside a whole row is paired; a member under the order gives nothing. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

section any
variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n : ℕ} {dir : Bool}

/-- **A kept row makes no member bid on an inner side.** -/
theorem Clean.kept_quiet (C : Clean j z a N) (nN : n ≤ N) (c : claim j z k (date a n)) (e0 : 0 ≤ edge k dir) (eQ : edge k dir < (j.s.Q:ℤ)-1)
    (K : keptAt j z a n) : ¬announces (j.readControl (pt j z k) (date a n)) dir := by
  rcases K with w|o
  · obtain ⟨_,_,s⟩ := partner_of (w _ e0 eQ)
    have cl : ¬shadow j.A (pt j z k) dir (date a n) := by
      obtain ⟨i,hi⟩ : ∃ i : ℕ, edge k dir = i := ⟨(edge k dir).toNat,by omega⟩
      have x := C.sight_clear true i n (by omega) nN
      cases dir
      · have : spot j true (i+1) = k := by change k-1 = _ at hi; unfold spot; simp; omega
        rw [this] at x; exact x.2
      · have : spot j true i = k := by change k = _ at hi; unfold spot; simp; omega
        rw [this] at x; exact x.1
    obtain ⟨adj,sd⟩ := sees s cl
    refine fun h => h.1.1.2.1 ⟨adj,?_⟩
    have sd' : (cells (j.readControl (pt j z k) (date a n))).side dir = j.occupant (Gap15.near j.A (pt j z k) dir) (date a n) := by
      rw [sd]; rfl
    change siblings (j.occupant (pt j z k) (date a n)) ((cells (j.readControl (pt j z k) (date a n))).side dir) dir
    rw [sd']
    exact s
  · exact fun h => Window.giver_order (dir := !dir) h.1.2 (o k c)

end any

variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {x o z k : ℤ} {lo lo' : Time} {a N n h r₀ : ℕ}

/-- No claim of an overlapping base near a hot date. -/
theorem Clean.hot_alone {D : Bool} (P : Clean j o a N) (A : armSites j o a N) (dry : j.rimClear o lo (date a N)) (l : lo+j.s.high < date a 0)
    (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q) (ez : z = pt j o (sign D*j.s.Q)) (C : Clean j z a N)
    (late : bareN j+1000*(j.s.Q*highN j.s) ≤ h) (hN : h+600*(j.s.Q*highN j.s) ≤ N)
    (beside : ∀ z', z' ≠ z → |z'-z| < (j.s.Q:ℤ)*j.s.B → Clean j z' a N) (k0 : 0 ≤ k) (kQ : k < j.s.Q)
    (on : arm j (pt j z k) (date a h)) (ng : ¬seedAt j (pt j z k) (date a h)) (ad : rawAt j (pt j z k) (date a h) = k+sign D*j.s.Q)
    (last : ageOf j (pt j z k) (date a h) = j.s.U-1) : alone j z (a+(h-1000*(j.s.Q*highN j.s))) (1600*(j.s.Q*highN j.s)) := by
  have Q1 := (stages j.s).1
  have H1 : 1 ≤ highN j.s := (low_pos j.s).trans_le (low_high j.s)
  obtain ⟨s,run,aims,k₁,k10,k1Q,low₁⟩ := P.hot_run A dry l K wide ez C late (by omega) k0 kQ on ng ad last
  intro z' ne near k n nN c
  obtain ⟨r,hr⟩ : ∃ r, r = h-1000*(j.s.Q*highN j.s)-99000000000*(j.s.Q*highN j.s) := ⟨_,rfl⟩
  have big : 1800000000000*(j.s.Q*highN j.s) ≤ bareN j := by unfold bareN spanN; omega
  have C3 : Clean j z' (a+r) (99000001600*(j.s.Q*highN j.s)) := (beside z' ne near).part (by omega)
  have b := C3.beside_full wide ne near (by unfold reachN; omega) (by omega) (fun m mM l l0 lQ => by
    rw [date_shift]
    exact aims (r+m) (by omega) (by omega) l l0 lQ) (99000000000*(j.s.Q*highN j.s)+n) (by omega) (by omega) k
  rw [date_shift] at b c
  rw [show r+(99000000000*(j.s.Q*highN j.s)+n) = h-1000*(j.s.Q*highN j.s)+n by omega] at b
  exact b c

/-- **A late conversion has a full arm.** As `Flanked.word`. -/
theorem Flanked.turning (F : Flanked g j z a N lo lo') (C : Clean j z a N) (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q)
    (late : convN j ≤ h) (hN : h+600*(j.s.Q*highN j.s) ≤ N) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (on : aimed j z k (date a h))
    (last : ageOf j (pt j z k) (date a h) = j.s.U-1) (ng : ¬seedAt j (pt j z k) (date a h)) : SteadyBirth.turning j z a h := by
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
  have dry : j.rimClear (besideRow j z D) lo (date (a+r) L) := fun x r v l h => (F.rim D) x r v l (h.trans top)
  have on' : arm j (pt j z k) (date (a+r) (convN j)) := by rw [eh]; exact on.1
  have ng' : ¬seedAt j (pt j z k) (date (a+r) (convN j)) := by rw [eh]; exact ng
  have ad' : rawAt j (pt j z k) (date (a+r) (convN j)) = k+sign D*j.s.Q := by rw [eh]; exact ad
  have last' : ageOf j (pt j z k) (date (a+r) (convN j)) = j.s.U-1 := by rw [eh]; exact last
  have l1 : bareN j+1000*(j.s.Q*highN j.s) ≤ convN j := by rw [← hX]; omega
  have l2 : convN j+600*(j.s.Q*highN j.s) ≤ L := by rw [← hX]; omega
  have al := ((F.row D).part rL).hot_alone A' dry (F.low.trans_le base) K wide (besideRow_eq j z D) (C.part rL) l1 l2
    (fun z' ne near => (F.near z' ne near).part rL) k0 kQ on' ng' ad' last'
  obtain ⟨q,q1,q2,_,_,fr,mix⟩ := ((F.row D).part rL).hot_fresh A' dry (F.low.trans_le base) K wide (besideRow_eq j z D) T l1 (C.part rL) size O' l1 l2 al
    k0 kQ on' ng' ad' last'
  refine ⟨D,r+q,by omega,by omega,fun m m1 m2 => ?_,fun l l0 lQ m m1 m2 => ?_⟩
  · obtain ⟨m',rfl⟩ : ∃ m', m = r+m' := ⟨m-r,by omega⟩
    exact fresh_shift (fr m' (by omega) (by omega))
  · obtain ⟨m',rfl⟩ : ∃ m', m = r+m' := ⟨m-r,by omega⟩
    have := mix l l0 lQ m' (by omega) (by omega)
    rwa [e] at this

end
end Gacs.Paper.SteadyBirth
