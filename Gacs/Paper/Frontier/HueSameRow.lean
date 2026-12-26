module

public import Gacs.Paper.Frontier.HueOnRow

/-! §21.12. Two cells on ropes to full rows of one date, with homes close to each other, have only cells of the same grid between them. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
open Control
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
noncomputable section
open Seventeen.Locus Gap15 Cradle Cradle.Glass Ribbon
open Stage Cradle.Splice Ridge
open FirstHue (byStart)
variable {g : Goal}

section row
variable {j : MachineStage g} {o o' q : ℤ} {s : Time}

theorem FullRow.cover (r : FullRow j o s) (lo : o ≤ q) (hi : q < o+(j.s.Q:ℤ)*j.s.B) :
    ∃ m, j.present m s ∧ |m-q| < j.s.B ∧ (j.s.B:ℤ) ∣ m-o := by
  have b0 : 0 < (j.s.B:ℤ) := by exact_mod_cast (limits j.s).2.1
  have e := Int.emod_add_mul_ediv (q-o) (j.s.B:ℤ)
  have a := Int.emod_nonneg (q-o) b0.ne'
  have b := Int.emod_lt_of_pos (q-o) b0
  have k0 : 0 ≤ (q-o)/(j.s.B:ℤ) := Int.ediv_nonneg (by omega) b0.le
  have k1 : (q-o)/(j.s.B:ℤ) < j.s.Q := Int.ediv_lt_of_lt_mul b0 (by omega)
  obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le k0
  rw [hk] at e k1
  have p := r k (by exact_mod_cast k1)
  refine ⟨pitch j o k,p,?_,⟨k,?_⟩⟩
  · change |o+(k:ℤ)*j.s.B-q| < j.s.B
    rw [mul_comm (j.s.B:ℤ)] at e
    rw [abs_lt]
    omega
  change o+(k:ℤ)*j.s.B-o = j.s.B*(k:ℤ)
  ring

theorem FullRow.grid (r : FullRow j o s) (r' : FullRow j o' s) (near : |o'-o| < (j.s.Q:ℤ)*j.s.B) : (j.s.B:ℤ) ∣ o'-o := by
  have b0 : 0 < (j.s.B:ℤ) := by exact_mod_cast (limits j.s).2.1
  have q0 : 0 < j.s.Q := by have := reach_modulus j.s; omega
  have half {a b : ℤ} (r : FullRow j a s) (r' : FullRow j b s) (ab : a ≤ b) (hi : b < a+(j.s.Q:ℤ)*j.s.B) : (j.s.B:ℤ) ∣ b-a := by
    obtain ⟨m,pm,near,g⟩ := r.cover ab hi
    have pb := r' 0 q0
    rw [show pitch j b 0 = b by change b+((0:ℕ):ℤ)*_ = b; simp] at pb
    have legal := j.ground.regular.legal s
    rw [abs_lt] at near
    rcases lt_trichotomy m b with h|h|h
    · have := legal m b pm pb h
      change m+(j.s.B:ℤ) ≤ b at this
      omega
    · exact h ▸ g
    have := legal b m pb pm h
    change b+(j.s.B:ℤ) ≤ m at this
    omega
  rw [abs_lt] at near
  rcases le_total o o' with h|h
  · exact half r r' h (by omega)
  rw [←dvd_neg,neg_sub]
  exact half r' r h (by omega)

end row

variable {R : Gacs.Paper.Frontier.Rise (Assembly.receiver.design g) g.val} {o o' x y q : ℤ} {t v w : Time} {d d' : Bool} {i : ℕ}

/-- The rope at an earlier date. -/
theorem OnRow.back (X : OnRow R t d x v i o) (lo : rowDate (lower R) t i ≤ w) (hi : w ≤ v) :
    ∃ y, OnRow R t d y w i o ∧ Trace (Rope (lower R) d o) (lower R).s.B x v y w := by
  obtain ⟨a,b,_,c,_,k,on,T⟩ := X
  obtain ⟨y,T₁,T₂⟩ := T.cut lo hi
  exact ⟨y,⟨a,b,lo,c,T₂.head.2,k,on,T₂⟩,T₁⟩

theorem OnRow.between (init : (lower R).startBirth) (up : (lower R).s.n ≠ 0)
    (home : |o-R.x| ≤ 5354*Lift21.big (Assembly.receiver.design g).plan R.n) (date : byStart R v)
    (X : OnRow R t d x v i o) (Y : OnRow R t d' y v i o') (close : 2*|o'-o| ≤ ((lower R).s.Q:ℤ)*(lower R).s.B)
    (xq : x < q) (qy : q < y) (on : (lower R).present q v) : ((lower R).s.B:ℤ) ∣ q-x := by
  have b0 : 0 < ((lower R).s.B:ℤ) := by exact_mod_cast (limits (lower R).s).2.1
  have big : 1000*((lower R).s.B:ℤ) ≤ ((lower R).s.Q:ℤ)*(lower R).s.B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1000 ≤ (lower R).s.Q by have := reach_modulus (lower R).s;omega)) b0.le
  obtain ⟨_,late,_,row,_,k,hk,T⟩ := X
  obtain ⟨_,_,_,row',_,k',hk',T'⟩ := Y
  have grid := row.grid row' (by omega)
  have start : pitch (lower R) o k = o+(k:ℤ)*(lower R).s.B := rfl
  have stop : pitch (lower R) o' k' = o'+(k':ℤ)*(lower R).s.B := rfl
  have kB : 0 ≤ (k:ℤ)*(lower R).s.B := by positivity
  have kB' : (k':ℤ)*(lower R).s.B < ((lower R).s.Q:ℤ)*(lower R).s.B := mul_lt_mul_of_pos_right (by exact_mod_cast hk') b0
  by_contra off
  refine no_stranger_low R init up late (o:=o) (o':=o') home date grid (by omega) ?_ T T' xq qy on fun h => off ?_
  · intro e lo hi
    rw [start] at lo
    rw [stop] at hi
    have c := abs_le.mp (le_refl |o'-o|)
    by_cases inn : e < o+((lower R).s.Q:ℤ)*(lower R).s.B
    · exact row.cover (by omega) inn
    obtain ⟨m,a,b,c⟩ := row'.cover (q:=e) (by omega) (by omega)
    refine ⟨m,a,b,?_⟩
    have := dvd_add c grid
    rwa [sub_add_sub_cancel] at this
  have := dvd_sub h T.head.1.2
  rwa [sub_sub_sub_cancel_right] at this

/-- `between` in either direction, with the grid of one rope. -/
theorem OnRow.inside (init : (lower R).startBirth) (up : (lower R).s.n ≠ 0)
    (home : |o-R.x| ≤ 5354*Lift21.big (Assembly.receiver.design g).plan R.n)
    (home' : |o'-R.x| ≤ 5354*Lift21.big (Assembly.receiver.design g).plan R.n) (date : byStart R v)
    (X : OnRow R t d x v i o) (Y : OnRow R t d' y v i o') (close : 2*|o'-o| ≤ ((lower R).s.Q:ℤ)*(lower R).s.B)
    (mid : x < q ∧ q < y ∨ y < q ∧ q < x) (on : (lower R).present q v) : ((lower R).s.B:ℤ) ∣ q-o := by
  have gx : ((lower R).s.B:ℤ) ∣ x-o := by obtain ⟨_,_,_,_,_,_,_,T⟩ := X; exact T.head.1.2
  rcases mid with ⟨a,b⟩|⟨a,b⟩
  · have := dvd_add (X.between init up home date Y close a b on) gx
    rwa [sub_add_sub_cancel] at this
  have h := Y.between init up home' date X (by rwa [abs_sub_comm]) a b on
  have b0 : 0 < ((lower R).s.B:ℤ) := by exact_mod_cast (limits (lower R).s).2.1
  have q0 : 0 < ((lower R).s.Q:ℤ) := by exact_mod_cast (show 0 < (lower R).s.Q by have := reach_modulus (lower R).s;omega)
  have grid := X.2.2.2.1.grid Y.2.2.2.1 (by have := mul_pos q0 b0; omega)
  have gy : ((lower R).s.B:ℤ) ∣ y-o' := by obtain ⟨_,_,_,_,_,_,_,T⟩ := Y; exact T.head.1.2
  have := dvd_add (dvd_add h gy) grid
  rwa [sub_add_sub_cancel,sub_add_sub_cancel] at this

#print axioms OnRow.between
#print axioms OnRow.inside
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
