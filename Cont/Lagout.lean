module

public import Cont.Armless
public import Cont.Flavor
public import Cont.Overarm

/-! **An arm is about as old as its first cell**, at any age. Above the age `stopAt` the first cell of an arm needs no root any more, but each
later cell still needs its inner neighbour. So the ages fall by at most one for each pitch, 534 upper dwells later. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {o x : ℤ} {a N n m r G : ℕ} {D : Bool}

theorem ext_back (S : Ext.Site j x a N) : Site j x a N := ⟨S.fund,S.warm,S.tests⟩

/-- The inner side of an arm cell at the pitch k+2 is not shut. -/
theorem Ext.open_in {k : ℕ} (k1 : 1 ≤ k) (on : Ext.onAt j o D a (k+1) n) :
    ¬shutAt j (Ext.spot j o D ((k+1:ℕ):ℤ)) (date a n) (!D) := by
  have far := (Ext.wing_far on.1).2
  have aw := on.2
  rw [aw] at far
  have Q2 := two_le j
  rintro (⟨_,h⟩|⟨h,_⟩)
  · have e : SteadyBirth.rawAt j (Ext.spot j o D ((k+1:ℕ):ℤ)) (date a n) =
        ((j.data (Ext.spot j o D ((k+1:ℕ):ℤ)) (date a n)).repair.addr.val:ℤ) := rfl
    rw [e] at h
    generalize ((j.data (Ext.spot j o D ((k+1:ℕ):ℤ)) (date a n)).repair.addr.val:ℤ) = r at aw h
    unfold away at aw
    push_cast at far aw
    cases D
    · simp only [Bool.false_eq_true,ite_false,Bool.not_false,endAddr,ite_true] at aw h
      have q := Int.emod_emod_of_dvd r (dvd_refl (j.s.Q:ℤ))
      have : r = (j.s.Q:ℤ)-1-(k:ℤ)+(j.s.Q:ℤ)*(-1) := by omega
      rw [this,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)] at h
      omega
    · simp only [ite_true,Bool.not_true,endAddr,Bool.false_eq_true,ite_false] at aw h
      have : r = (k:ℤ)+(j.s.Q:ℤ)*1 := by omega
      rw [this,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)] at h
      omega
  · exact Ext.wing_ng on.1 h

/-- **The ages of an arm from its first cell outward.** -/
theorem Ext.lag_out (sites : ∀ k : ℕ, k ≤ j.s.Q+1 → Ext.Site j (Ext.spot j o D (k:ℤ)) a N) (late : j.s.Q*(266*highN j.s) ≤ r)
    (GU : G+1 < j.s.U)
    (one : ∀ n, r ≤ n → n ≤ N → Ext.onAt j o D a 1 n → growAt j.s-j.s.Q < Ext.ageAt j o D a 1 n → G ≤ Ext.ageAt j o D a 1 n)
    (k : ℕ) (k1 : 1 ≤ k) :
    ∀ n, n ≤ N → r+k*(534*highN j.s) ≤ n → Ext.onAt j o D a k n → growAt j.s-j.s.Q < Ext.ageAt j o D a k n →
      G < Ext.ageAt j o D a k n+k := by
  have H1 : 1 ≤ highN j.s := (low_pos j.s).trans_le (low_high j.s)
  have F := (sites 0 (Nat.zero_le _)).fund
  have rm := Ext.room F
  have gp : ∀ m n, r ≤ n → n ≤ N → Ext.onAt j o D a m n → Ext.ageAt j o D a m n ≠ growAt j.s-j.s.Q := fun m n x y h =>
    Ext.gap_empty sites (by omega) y h
  induction k, k1 using Nat.le_induction with
  | base => intro n nN l on ab; have := one n (by omega) nN on ab; omega
  | succ k k1 ih =>
    intro n nN late' h ab
    rw [Nat.add_mul,Nat.one_mul] at late'
    by_contra young
    have mQ : k+1 ≤ j.s.Q+1 := by have := (Ext.wing_far h.1).2; have := h.2; omega
    have S : Ext.Site j (Ext.spot j o D ((k+1:ℕ):ℤ)) a N := sites (k+1) mQ
    have S' := ext_back S
    obtain ⟨f,fn,all,st⟩ := run_start (P := fun i => r ≤ i → Ext.aboveAt j o D (growAt j.s-j.s.Q) a (k+1) i) (fun _ => ⟨h,ab⟩)
    by_cases long : f+533*highN j.s ≤ n
    · have on (i : ℕ) (x : n ≤ i+533*highN j.s) (y : i ≤ n) : Ext.aboveAt j o D (growAt j.s-j.s.Q) a (k+1) i := all i (by omega) y (by omega)
      have mono (i i' : ℕ) (x : n ≤ i+533*highN j.s) (y : i ≤ i') (z : i' ≤ n) : Ext.ageAt j o D a (k+1) i ≤ Ext.ageAt j o D a (k+1) i' :=
        (S.keeps y (by omega) fun q u v => Ext.wing_arm (on q (by omega) (by omega)).1.1).2
      obtain ⟨i,mi,iN,sib⟩ : ∃ i, n ≤ i+533*highN j.s ∧ i ≤ n ∧ siblings (atCell j.A ⟨Ext.spot j o D ((k+1:ℕ):ℤ),date a i⟩)
          (atCell j.A ⟨Gap15.near j.A (Ext.spot j o D ((k+1:ℕ):ℤ)) (!D),date a i⟩) (!D) := by
        by_cases c : Ext.ageAt j o D a (k+1) (n-267*highN j.s) ≤ stopAt j.s
        · obtain ⟨i,x,y,z⟩ := S.inner_partner (D := D) (m := n-533*highN j.s) (n := n-267*highN j.s) (by omega) (by omega)
            (fun i x y => (on i (by omega) (by omega)).1.1) fun i x y => (mono i _ (by omega) y (by omega)).trans c
          exact ⟨i,by omega,by omega,z⟩
        · obtain ⟨i,x,y,z⟩ := S'.partner_open (m := n-267*highN j.s) (n := n) (dir := !D) (by omega) nN
            (fun i x y => Ext.wing_arm (on i (by omega) (by omega)).1.1) (fun i x y => ⟨by
              have := mono _ i (by omega) x y
              change stopAt j.s < Ext.ageAt j o D a (k+1) i
              omega,by
              have := mono i n (by omega) y le_rfl
              change Ext.ageAt j o D a (k+1) i < _
              omega⟩) (Ext.open_in k1 h)
          exact ⟨i,by omega,y,z⟩
      obtain ⟨on',ab'⟩ := on i mi iN
      have ag := mono i n mi iN le_rfl
      rw [Ext.spot_in (by omega),Nat.add_sub_cancel] at sib
      have sib' : siblings (j.data (Ext.spot j o D ((k+1:ℕ):ℤ)) (date a i)).repair.toCell
        (j.data (Ext.spot j o D (k:ℤ)) (date a i)).repair.toCell (!D) := sib
      have top : Ext.ageAt j o D a (k+1) i+1 < j.s.U := by omega
      have lay : Ext.ageAt j o D a (k+1) i ≤ Ext.ageAt j o D a k i+1 ∧ Ext.ageAt j o D a k i ≤ Ext.ageAt j o D a (k+1) i+1 :=
        Ext.layer_of sib' (by change 0 < Ext.ageAt j o D a (k+1) i; omega) top
      obtain ⟨_,live,w,_,_⟩ := id sib'
      rcases w with ⟨_,z,e,_,_⟩|cut
      · have ng : (j.data (Ext.spot j o D (k:ℤ)) (date a i)).kind ≠ .germ := fun g => Ext.wing_ng on'.1 (e.mpr g)
        have st' := away_step (s := j.s) D (!D) (j.data (Ext.spot j o D ((k+1:ℕ):ℤ)) (date a i)).repair.addr.val
        rw [←z,on'.2,ite_eq_right (by cases D <;> simp)] at st'
        have kin := Ext.kin_at (D := D) live ng (by omega)
        have ok : Ext.onAt j o D a k i := ⟨kin.1 (by omega),by omega⟩
        have ne := gp k i (by omega) (by omega) ok
        have := ih i (by omega) (by omega) ok (by omega)
        omega
      · have q1 : 1 ≤ j.s.Q := by have := two_le j; omega
        rcases cut.crossing with x|x
        · have := x.2.1
          change Ext.ageAt j o D a (k+1) i = 0 at this
          omega
        · have := x.2.2
          change Ext.ageAt j o D a (k+1) i = j.s.U-1 at this
          omega
    · -- written in the window: the writer is as old
      have f1 : r < f := by omega
      have off : ¬Ext.aboveAt j o D (growAt j.s-j.s.Q) a (k+1) (f-1) := by
        have := st.resolve_left (by omega)
        push Not at this
        exact this.2
      have here := all f le_rfl fn (by omega)
      have offon : ¬Ext.onAt j o D a (k+1) (f-1) := fun on0 => by
        have e := gp (k+1) (f-1) (by omega) (by omega) on0
        have s := S.single (n := f-1) (by omega) (Ext.wing_arm on0.1) (by rw [Nat.sub_add_cancel (by omega)]; exact Ext.wing_arm here.1.1)
        rw [Nat.sub_add_cancel (by omega)] at s
        have h2 := here.2
        have : ¬growAt j.s-j.s.Q < Ext.ageAt j o D a (k+1) (f-1) := fun q => off ⟨on0,q⟩
        unfold Ext.ageAt at *
        omega
      have b := (Ext.strip sites).born (k+1) (f-1) (by omega) (by omega) (by omega) offon (by rw [Nat.sub_add_cancel (by omega)]; exact here.1)
      rw [Nat.sub_add_cancel (by omega),Nat.add_sub_cancel] at b
      obtain ⟨_,i,i1,i2,who,same⟩ := b
      have ag := (S.keeps fn nN fun q u v => Ext.wing_arm (all q u v (by omega)).1.1).2
      change Ext.ageAt j o D a (k+1) f ≤ Ext.ageAt j o D a (k+1) n at ag
      rcases who with on|⟨k0,_⟩
      · have := ih i (by omega) (by omega) on (by rw [same]; exact here.2)
        omega
      · omega

end
end Gacs.Paper.SteadyBirth
