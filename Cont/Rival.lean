module

public import Cont.Strip

/-! **A standing row keeps other rows out.** While a row o has all its claims, no row whose body overlaps the body of o converts an
arm: all pitches of such a row would have been arms before (`Rowsites.full`), and one of them lies over a claim of o. So after one
settling time these rows are bare. No rule change is used. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {o y z k l : ℤ} {a N n m r S : ℕ} {t : Time}

/-- Two live cells less than a body apart are the same cell. -/
theorem same_place (c : claim j o k t) (live : (j.A.F (j.A.h y t)).kind.live) (low : pt j o k-j.s.B < y)
    (high : y < pt j o k+j.s.B) : y = pt j o k := by
  by_contra ne
  have g := j.ground
  have legal : separated j.A.M.L.vacancy j.A.M.B (atTime j.A.h t) := g.regular.legal t
  have pc : occupied j.A.M.L.vacancy (j.A.h (pt j o k) t) := (g.letters _ (by
    rw [show (j.A.F (j.A.h (pt j o k) t)).kind = .member from c.1]; trivial)).1
  have py : occupied j.A.M.L.vacancy (j.A.h y t) := (g.letters _ live).1
  have b : j.A.M.B = j.s.B := rfl
  rcases lt_or_gt_of_ne ne with q|q
  · have := legal _ _ py pc q
    rw [b] at this; omega
  · have := legal _ _ pc py q
    rw [b] at this; omega

/-- Bodies of two bases which overlap have two cells which overlap. -/
theorem crossing (j : Stage p d) (ne : z ≠ o) (low : o-(j.s.Q:ℤ)*j.s.B < z) (high : z < o+(j.s.Q:ℤ)*j.s.B) :
    ∃ l k : ℤ, 0 ≤ l ∧ l < j.s.Q ∧ 0 ≤ k ∧ k < j.s.Q ∧ pt j o k-j.s.B < pt j z l ∧ pt j z l < pt j o k+j.s.B ∧
      (pt j z l = pt j o k → l ≠ k) := by
  have b : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have q2 := two_le j
  have diff : ∀ l k, pt j z l = pt j o k → l ≠ k := by
    intro l k e q
    subst q
    unfold pt at e
    exact ne (by linarith)
  rcases lt_or_gt_of_ne ne with h|h
  · -- the last pitch of z
    obtain ⟨k,k0,kQ,k1,k2⟩ : ∃ k : ℤ, 0 ≤ k ∧ k < j.s.Q ∧ k*j.s.B ≤ o-z ∧ o-z < k*j.s.B+j.s.B := by
      refine ⟨(o-z)/j.s.B,Int.ediv_nonneg (by linarith) b.le,Int.ediv_lt_of_lt_mul b (by linarith),?_,?_⟩
      · exact Int.ediv_mul_le _ b.ne'
      · have := Int.lt_ediv_add_one_mul_self (o-z) b
        linarith
    refine ⟨(j.s.Q:ℤ)-1,(j.s.Q:ℤ)-1-k,by omega,by omega,by omega,by omega,?_,?_,diff _ _⟩ <;> unfold pt <;>
      rw [sub_mul ((j.s.Q:ℤ)-1)] <;> linarith
  · obtain ⟨k,k0,kQ,k1,k2⟩ : ∃ k : ℤ, 0 ≤ k ∧ k < j.s.Q ∧ k*j.s.B ≤ z-o ∧ z-o < k*j.s.B+j.s.B := by
      refine ⟨(z-o)/j.s.B,Int.ediv_nonneg (by linarith) b.le,Int.ediv_lt_of_lt_mul b (by linarith),?_,?_⟩
      · exact Int.ediv_mul_le _ b.ne'
      · have := Int.lt_ediv_add_one_mul_self (z-o) b
        linarith
    refine ⟨0,k,le_rfl,by omega,k0,kQ,?_,?_,diff _ _⟩ <;> unfold pt <;> linarith

/-- The row o has all its claims. -/
def upright (j : Stage p d) (o : ℤ) (t : Time) : Prop := ∀ k : ℤ, 0 ≤ k → k < j.s.Q → claim j o k t

/-- **No arm of an overlapping row comes to its last age.** -/
theorem Rowsites.rival (R : Rowsites j z a N) (short : N ≤ reachN j) (ne : z ≠ o) (low : o-(j.s.Q:ℤ)*j.s.B < z)
    (high : z < o+(j.s.Q:ℤ)*j.s.B) (st : upright j o (date a m)) (mn : m+533*(j.s.Q*highN j.s) ≤ n) (nN : n ≤ N) :
    ¬hot j z a n := by
  rintro ⟨i,i0,iQ,on,last⟩
  obtain ⟨l,k,l0,lQ,k0,kQ,x,y,_⟩ := crossing j ne low high
  have w := R.full short nN on (by omega) i0 iQ l0 lQ mn
  have c := st k k0 kQ
  have e := same_place c w.1.1 x y
  have nm := w.1.2
  rw [e] at nm
  exact nm c.1

/-- Two overlapping rows do not both stand. -/
theorem upright.alone (s : upright j o t) (s' : upright j z t) (low : o-(j.s.Q:ℤ)*j.s.B < z) (high : z < o+(j.s.Q:ℤ)*j.s.B) :
    z = o := by
  by_contra ne
  obtain ⟨l,k,l0,lQ,k0,kQ,x,y,no⟩ := crossing j ne low high
  have c := s k k0 kQ
  have c' := s' l l0 lQ
  have e := same_place c (by rw [show (j.A.F (j.A.h (pt j z l) t)).kind = .member from c'.1]; trivial) x y
  refine no e (c'.2.symm.trans ?_)
  rw [e]
  exact c.2

theorem whole.upright (h : whole j z a n) : upright j z (date a n) := fun k k0 kQ => by
  have q2 := two_le j
  rcases lt_or_ge (k+1) j.s.Q with q|q
  · exact (h k k0 (by omega)).1
  · have := (h (k-1) (by omega) (by omega)).2.1
    rwa [show k-1+1 = k by ring] at this

/-- **A standing row keeps every overlapping row bare.** From one settling time on. -/
theorem Clean.kept_out_short (C : Clean j z a N) (wide : 160000000000000000 ≤ j.s.Q) (short : N ≤ reachN j) (ne : z ≠ o)
    (low : o-(j.s.Q:ℤ)*j.s.B < z) (high : z < o+(j.s.Q:ℤ)*j.s.B) (st : ∀ i, i ≤ N → upright j o (date a i))
    (fit : 533*(j.s.Q*highN j.s)+highN j.s+warmup j+Window.seekN j ≤ N) :
    ∀ i, 533*(j.s.Q*highN j.s)+highN j.s+Window.seekN j ≤ i → i ≤ N → bare j z (date a i) := by
  intro i lo hi
  obtain ⟨q,q1,q2,h⟩ := C.after (S := 0) (m := 533*(j.s.Q*highN j.s)+highN j.s) wide (Nat.zero_le _) (Nat.le_add_left _ _) (by omega)
    fun n nN x => C.rowsites.rival short ne low high (st 0 (Nat.zero_le _)) (by omega) nN
  rcases h with h|h
  · exact (ne ((st q (by omega)).alone (h q le_rfl le_rfl).upright low high)).elim
  · exact h i (by omega) hi

/-- The same on a strip of any length: the claim is proved on a short window around each date. -/
theorem Clean.kept_out (C : Clean j z a N) (wide : 160000000000000000 ≤ j.s.Q) (ne : z ≠ o)
    (low : o-(j.s.Q:ℤ)*j.s.B < z) (high : z < o+(j.s.Q:ℤ)*j.s.B) (st : ∀ i, i ≤ N → upright j o (date a i))
    (fit : 533*(j.s.Q*highN j.s)+highN j.s+warmup j+Window.seekN j ≤ N) :
    ∀ i, 533*(j.s.Q*highN j.s)+highN j.s+Window.seekN j ≤ i → i ≤ N → bare j z (date a i) := by
  intro i lo hi
  have big := Nat.mul_le_mul_right (highN j.s) wide
  have wu : warmup j = 50*highN j.s := rfl
  have sk : Window.seekN j = 98000000000*(j.s.Q*highN j.s) := rfl
  obtain ⟨L,hL⟩ : ∃ L, L = 533*(j.s.Q*highN j.s)+highN j.s+Window.seekN j := ⟨_,rfl⟩
  obtain ⟨r,hr⟩ : ∃ r, r = min (i-L) (N-L-warmup j) := ⟨_,rfl⟩
  have h := (C.part (m := r) (n := L+warmup j) (by omega)).kept_out_short wide (by unfold reachN; omega) ne low high
    (fun i h => by rw [date_shift]; exact st _ (by omega)) (by omega) (i-r) (by omega) (by omega)
  rwa [date_shift,show r+(i-r) = i by omega] at h

end
end Gacs.Paper.SteadyBirth
