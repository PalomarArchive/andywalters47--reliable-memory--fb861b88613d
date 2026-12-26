module

public import Cont.Edge

/-! **A full arm keeps other rows away.** While every pitch of z holds an arm cell aimed at z, no other base which overlaps the body
of z can have a whole row or a full arm. So on a clean strip such a base is bare from 99 * 10^9 Q H after the start on. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {x y z z' k : ℤ} {a N M n : ℕ} {t : Time}

/-- Two live cells less than a body apart are one cell. -/
theorem live_apart (lx : (j.A.F (j.A.h x t)).kind.live) (ly : (j.A.F (j.A.h y t)).kind.live) (near : |x-y| < (j.s.B:ℤ)) : x = y := by
  by_contra ne
  have g := j.ground
  have legal : separated j.A.M.L.vacancy j.A.M.B (atTime j.A.h t) := g.regular.legal t
  have b : j.A.M.B = j.s.B := rfl
  have near := abs_lt.mp near
  rcases lt_or_gt_of_ne ne with q|q
  · have := legal _ _ (g.letters _ lx).1 (g.letters _ ly).1 q
    rw [b] at this; omega
  · have := legal _ _ (g.letters _ ly).1 (g.letters _ lx).1 q
    rw [b] at this; omega

/-- Two bases which overlap have two pitches of different number less than a body apart. -/
theorem overlap_pair (ne : z' ≠ z) (near : |z'-z| < (j.s.Q:ℤ)*j.s.B) :
    ∃ l l' : ℤ, 0 ≤ l ∧ l < j.s.Q ∧ 0 ≤ l' ∧ l' < j.s.Q ∧ |pt j z l-pt j z' l'| < (j.s.B:ℤ) ∧ (pt j z l = pt j z' l' → l ≠ l') := by
  have B0 : (0:ℤ) < j.s.B := by
    by_contra h
    have e : (j.s.B:ℤ) = 0 := by omega
    rw [e,mul_zero] at near
    exact absurd near (not_lt.mpr (abs_nonneg _))
  have Q0 : (0:ℤ) < j.s.Q := by have := two_le j; omega
  obtain ⟨lo,hi⟩ := abs_lt.mp near
  have part (v : ℤ) (v0 : 0 ≤ v) (vQ : v < (j.s.Q:ℤ)*j.s.B) :
      0 ≤ v/j.s.B ∧ v/j.s.B < j.s.Q ∧ 0 ≤ v-(v/j.s.B)*j.s.B ∧ v-(v/j.s.B)*j.s.B < j.s.B := by
    have e := Int.ediv_mul_add_emod v j.s.B
    have r0 := Int.emod_nonneg v B0.ne'
    have r1 := Int.emod_lt_of_pos v B0
    exact ⟨Int.ediv_nonneg v0 B0.le,Int.ediv_lt_of_lt_mul B0 vQ,by omega,by omega⟩
  rcases le_total z z' with h|h
  · obtain ⟨e0,eQ,r0,r1⟩ := part (z'-z) (by omega) hi
    refine ⟨(z'-z)/j.s.B,0,e0,eQ,le_rfl,Q0,?_,fun e l => ?_⟩
    · unfold pt; rw [zero_mul,abs_lt]; constructor <;> omega
    · rw [l] at e
      unfold pt at e
      omega
  · obtain ⟨e0,eQ,r0,r1⟩ := part (z-z') (by omega) (by omega)
    refine ⟨0,(z-z')/j.s.B,le_rfl,Q0,e0,eQ,?_,fun e l => ?_⟩
    · unfold pt; rw [zero_mul,abs_lt]; constructor <;> omega
    · rw [← l] at e
      unfold pt at e
      omega

/-- Two overlapping bases do not both have a full arm. -/
theorem full_full (ne : z' ≠ z) (near : |z'-z| < (j.s.Q:ℤ)*j.s.B) (f : ∀ l : ℤ, 0 ≤ l → l < j.s.Q → aimed j z l t)
    (f' : ∀ l : ℤ, 0 ≤ l → l < j.s.Q → aimed j z' l t) : False := by
  obtain ⟨l,l',l0,lQ,l0',lQ',c,df⟩ := overlap_pair ne near
  have x := f l l0 lQ
  have x' := f' l' l0' lQ'
  have e := live_apart x.1.1 x'.1.1 c
  refine df e ?_
  rw [← x.2,← x'.2,e]

/-- A base which overlaps a full arm has no whole row. -/
theorem full_whole (ne : z' ≠ z) (near : |z'-z| < (j.s.Q:ℤ)*j.s.B) (f : ∀ l : ℤ, 0 ≤ l → l < j.s.Q → aimed j z l (date a n))
    (w : whole j z' a n) : False := by
  obtain ⟨l,l',l0,lQ,l0',lQ',c,_⟩ := overlap_pair ne near
  have x := f l l0 lQ
  have x' := (whole.claims w l0' lQ').1
  have k' : (j.A.F (j.A.h (pt j z' l') (date a n))).kind = .member := x'
  have e := live_apart x.1.1 (by rw [k']; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩) c
  exact x.1.2 (by rw [e]; exact k')

/-- **Beside a full arm an overlapping base becomes bare**, and stays so to the end of its clean strip. -/
theorem Clean.beside_full (C : Clean j z' a N) (wide : 160000000000000000 ≤ j.s.Q) (ne : z' ≠ z) (near : |z'-z| < (j.s.Q:ℤ)*j.s.B)
    (short : N ≤ reachN j) (long : 99000000000*(j.s.Q*highN j.s) ≤ N)
    (f : ∀ m, m ≤ 99000000000*(j.s.Q*highN j.s) → ∀ l : ℤ, 0 ≤ l → l < j.s.Q → aimed j z l (date a m)) :
    ∀ m, 99000000000*(j.s.Q*highN j.s) ≤ m → m ≤ N → bare j z' (date a m) := by
  have big := Nat.mul_le_mul_right (highN j.s) wide
  have H := highN_pos j
  have wu : warmup j = 50*highN j.s := rfl
  have sk : Window.seekN j = 98000000000*(j.s.Q*highN j.s) := rfl
  have bu : burst j = 533*(j.s.Q*highN j.s)+267*highN j.s := rfl
  have fin (q : ℕ) (q1 : q ≤ 99000000000*(j.s.Q*highN j.s)) (D : decidedBy j z' a N 0 q) :
      ∀ m, 99000000000*(j.s.Q*highN j.s) ≤ m → m ≤ N → bare j z' (date a m) := by
    obtain ⟨r,rq,_,w|b⟩ := D
    · exact (full_whole ne near (f r (by omega)) (w r le_rfl le_rfl)).elim
    · exact fun m m1 m2 => b m (by omega) m2
  rcases C.settles wide short (S := 0) (by omega) (by omega) with D|⟨h,hN,⟨k,k0,kQ,on,last⟩,_,D⟩
  · exact fin _ (by omega) D
  · rcases le_or_gt (533*(j.s.Q*highN j.s)) h with e|e
    · refine (full_full ne near (f 0 (Nat.zero_le _)) fun l l0 lQ => ?_).elim
      exact C.rowsites.full short hN on (by omega) k0 kQ l0 lQ (by omega)
    · exact fin _ (by omega) (D (by omega))

end
end Gacs.Paper.SteadyBirth
