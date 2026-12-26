module

public import Gacs.Paper.Frontier.HueSingle

/-! §21.12. The number of losses of a front in one sweep does not depend on the sizes: a body is told by the date of its full row and by the
place of its home up to half a colony, and each body answers for at most two losses. -/

@[expose] public section

namespace Gacs.Paper.Frontier.HueFilm
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus Cradle.Splice Control FirstHue
open scoped Classical ENNReal Control
open Nineteen Twenty Lift21 SelfOrg WorkBand.Cycle.Shelter.Duet.FirstInk Cradle Cradle.Glass
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable {g : Goal} {R : Gacs.Paper.Frontier.Rise (Assembly.receiver.design g) g.val}
variable {σ : ℤ} {J M : Bool} {lo hi lo' hi' : ℤ} {n : ℕ} {T : ℕ → Time} (V : Run (lower R) σ J M lo hi lo' hi' n T)
variable {m k : ℕ} {a e : ℤ} {q c : ℕ → ℤ} (X : V.film.Front m k a e q c) (kn : k ≤ n) (la : lo'+(lower R).M.B ≤ a) (eh : e+8*(lower R).M.B ≤ hi')
include X kn la eh

/-- An arm or a member at the front hangs on a full row, and so does the front cell. -/
theorem hooked_hung (big : 2*SelfOrg.cost ≤ (Assembly.receiver.design g).plan.R) {t : Time}
    (low : ∀ w, T 0 < w+(lower R).M.P.upper → t ≤ w) (high : T n ≤ t+2*(((lower R).s.Q:Time)*(lower R).s.high)) (date : byStart R (T n))
    (place : ∀ z, lo' ≤ z → z ≤ hi' → |σ*z-R.x| ≤ 5340*Lift21.big (Assembly.receiver.design g).plan R.n)
    {l : ℕ} (ml : m < l) (lk : l ≤ k) (h : Hooked (lower R) σ M T c l) :
    ∃ i < 2^28, ∃ o, Hung R t σ M T c l i o ∧ |o-R.x| ≤ 5354*Lift21.big (Assembly.receiver.design g).plan R.n := by
  have w0 : (0:ℤ) < (lower R).s.B := V.width
  have mb : ((lower R).M.B:ℤ) = (lower R).s.B := rfl
  have ratio : ((lower R).s.Q:ℤ)*(lower R).s.B = Lift21.big (Assembly.receiver.design g).plan R.n := by
    exact_mod_cast (limits (lower R).s).1.symm
  have huge : 1000*((lower R).s.B:ℤ) ≤ ((lower R).s.Q:ℤ)*(lower R).s.B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1000 ≤ (lower R).s.Q by have := reach_modulus (lower R).s;omega)) w0.le
  rw [mb] at la eh
  obtain ⟨x,w,h1,h2,solid,cap,ink,on,near⟩ := h
  rw [mb] at near
  have a1 := X.floor l ml lk
  have a2 := X.cap l ml.le lk
  have a3 := (X.pair l ml.le lk).lt
  rw [mb] at a2
  have good : Tinted (lower R) M (σ*c l) (T l) := (X.pair l ml.le lk).good
  have l1 : lo' ≤ c l := by omega
  have l2 : c l ≤ hi' := by omega
  have pl := place _ l1 l2
  have ln : T l ≤ T n := V.reel.mono (by omega) le_rfl
  have dx : |x-σ*c l| ≤ (lower R).s.B := V.near _ (by omega) (by omega)
  have xR : |x-R.x| ≤ 5351*Lift21.big (Assembly.receiver.design g).plan R.n := by
    have := abs_sub_le x (σ*c l) R.x
    omega
  obtain ⟨i,o,Z,d3⟩ := solid_on_row R big V.init V.up xR ((h2.trans ln).trans date) (low w h1) ((h2.trans ln).trans high) solid cap ink
  obtain ⟨small,Hs,ds,row,dist,κ,hκ,Tr⟩ := Z
  have gx : ((lower R).s.B:ℤ) ∣ x-o := Tr.head.1.2
  have dc : |σ*c l-o| ≤ 3*(((lower R).s.Q:ℤ)*(lower R).s.B)+(lower R).s.B := by
    have := abs_sub_le (σ*c l) x o
    rw [abs_sub_comm (σ*c l) x] at this
    omega
  have Tr' : Trace (Rope (lower R) M o) (lower R).s.B x (T l) (pitch (lower R) o κ) (rowDate (lower R) t i) :=
    (Trace.stay h2 fun u hu => ⟨⟨⟨on u hu.1 hu.2,
      (V.keep l1 l2 (by rw [mb]; omega) hu.1 (hu.2.trans ln) fun s h3 h4 => on s h3 (h4.trans hu.2)).trans ink⟩,gx⟩,dist⟩).append Tr
  refine ⟨i,small,o,⟨⟨small,Hs,ds.trans h2,row,by omega,κ,hκ,?_⟩,dc⟩,?_⟩
  · rcases near with e|e
    · have : x = σ*c l := by rw [←e,flip V.pm]
      rw [←this]; exact Tr'
    have e' : x = σ*c l+σ*(lower R).s.B := by
      have := congrArg (σ*·) e
      simp only [flip V.pm] at this
      rw [this]; ring
    refine .step le_rfl (fun u hu => ?_) ?_ Tr'
    · obtain rfl := le_antisymm hu.2 hu.1
      refine ⟨⟨good,?_⟩,by omega⟩
      rw [show σ*c l-o = x-o-σ*(lower R).s.B by rw [e']; ring]
      exact dvd_sub gx (Dvd.intro_left _ rfl)
    rcases V.pm with hσ|hσ <;> rw [e',hσ]
    · left; ring
    right; ring
  have := abs_sub_le o (σ*c l) R.x
  rw [abs_sub_comm o (σ*c l)] at this
  omega

theorem hung_count (big : 2*SelfOrg.cost ≤ (Assembly.receiver.design g).plan.R) {t : Time}
    (low : ∀ w, T 0 < w+(lower R).M.P.upper → t ≤ w) (high : T n ≤ t+2*(((lower R).s.Q:Time)*(lower R).s.high)) (date : byStart R (T n))
    (place : ∀ z, lo' ≤ z → z ≤ hi' → |σ*z-R.x| ≤ 5340*Lift21.big (Assembly.receiver.design g).plan R.n)
    (wide : e-a+20*((lower R).s.B:ℤ) ≤ ((lower R).s.Q:ℤ)*(lower R).s.B) : losses V.film c m k ≤ 2^35+1 := by
  have w0 : (0:ℤ) < (lower R).s.B := V.width
  have mb : ((lower R).M.B:ℤ) = (lower R).s.B := rfl
  have huge : 1000*((lower R).s.B:ℤ) ≤ ((lower R).s.Q:ℤ)*(lower R).s.B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1000 ≤ (lower R).s.Q by have := reach_modulus (lower R).s;omega)) w0.le
  let D := ((lower R).s.Q:ℤ)*(lower R).s.B/2
  let base := σ*a-5*(((lower R).s.Q:ℤ)*(lower R).s.B)
  have D0 : 0 < D := by unfold D; omega
  let hit : ℕ → Fin (2^28) × Fin 64 → Prop := fun l e => m < l ∧ ∃ o, Hung R t σ M T c l e.1 o ∧
    |o-R.x| ≤ 5354*Lift21.big (Assembly.receiver.design g).plan R.n ∧ (e.2.val:ℤ) = (o-base)/D
  have count := few (F:=V.film) (β:=Fin (2^28) × Fin 64) (m:=m) (k:=k) (c:=c) hit
    (fun i mi ik lost => V.off X kn la eh mi ik lost)
    (fun e' i l mi il lk h1 h2 s is sl => by
      obtain ⟨mi',o,H,ho,b⟩ := h1
      obtain ⟨_,o',H',ho',b'⟩ := h2
      refine (hung_single V X kn la eh wide ho ho' date mi' lk H H' ?_ s is sl).2
      have p := Int.emod_add_mul_ediv (o-base) D
      have p' := Int.emod_add_mul_ediv (o'-base) D
      rw [←b] at p
      rw [←b'] at p'
      have r1 := Int.emod_nonneg (o-base) D0.ne'
      have r2 := Int.emod_lt_of_pos (o-base) D0
      have r3 := Int.emod_nonneg (o'-base) D0.ne'
      have r4 := Int.emod_lt_of_pos (o'-base) D0
      have : |o'-o| ≤ D := by rw [abs_le]; constructor <;> linarith
      have : 2*D ≤ ((lower R).s.Q:ℤ)*(lower R).s.B := by unfold D; omega
      linarith)
    (fun i mi ik lost some => by
      obtain ⟨l,ml,lk,o,h⟩ := V.hook X kn la eh mi ik lost some
      have ml' : m < l := by
        refine ml.lt_of_ne fun eq => ?_
        subst eq
        have : losses V.film c m m = 0 := by simp [losses]
        omega
      obtain ⟨i₀,small,b,H,hb⟩ := hooked_hung V X kn la eh big low high date place ml' lk h
      have dist := H.2
      have a1 := X.floor l ml' lk
      have a2 := X.cap l ml lk
      have a3 := (X.pair l ml lk).lt
      rw [mb] at a2
      have side : |σ*c l-σ*a| ≤ ((lower R).s.Q:ℤ)*(lower R).s.B := by
        rw [abs_le]
        rcases V.pm with hσ|hσ <;> rw [hσ] <;> constructor <;> omega
      rw [abs_le] at side dist
      have u0 : 0 ≤ b-base := by unfold base; omega
      have u1 : b-base < 64*D := by unfold base D; omega
      have v0 : 0 ≤ (b-base)/D := Int.ediv_nonneg u0 D0.le
      have v1 : (b-base)/D < 64 := Int.ediv_lt_of_lt_mul D0 u1
      obtain ⟨z,hz⟩ := Int.eq_ofNat_of_zero_le v0
      exact ⟨l,(⟨i₀,small⟩,⟨z,by omega⟩),ml,lk,⟨ml',b,H,hb,hz.symm⟩,o⟩)
  refine count.trans ?_
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  norm_num

/-- **The front does not go far in one sweep.** -/
theorem front_short (big : 2*SelfOrg.cost ≤ (Assembly.receiver.design g).plan.R) {t : Time}
    (low : ∀ w, T 0 < w+(lower R).M.P.upper → t ≤ w) (high : T n ≤ t+2*(((lower R).s.Q:Time)*(lower R).s.high)) (date : byStart R (T n))
    (place : ∀ z, lo' ≤ z → z ≤ hi' → |σ*z-R.x| ≤ 5340*Lift21.big (Assembly.receiver.design g).plan R.n)
    (wide : e-a+20*((lower R).s.B:ℤ) ≤ ((lower R).s.Q:ℤ)*(lower R).s.B) (out : a ≤ q k) : c k ≤ a+2^38*((lower R).s.B:ℤ) := by
  have w0 : (0:ℤ) < (lower R).s.B := V.width
  have mb : ((lower R).M.B:ℤ) = (lower R).s.B := rfl
  have count := hung_count V X kn la eh big low high date place wide
  have mk : m < k := X.le.lt_of_ne fun h => by
    have := X.start
    rw [h] at this
    omega
  have rise := X.rise k X.le le_rfl
  have L := X.link m le_rfl mk
  have g := X.gap (m+1) (by omega) mk
  have s := X.start
  have l1 := L.low
  have l2 := L.top
  generalize losses V.film c m k = z at rise count
  rw [mb] at rise l1 l2 g
  have : (z:ℤ) ≤ 2^35+1 := by exact_mod_cast count
  have := mul_le_mul_of_nonneg_left this (show 0 ≤ 6*((lower R).s.B:ℤ) by omega)
  norm_num at this ⊢
  linarith

#print axioms front_short
end
end Gacs.Paper.Frontier.HueFilm
