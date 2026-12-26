module

public import Cont.Germline
public import Cont.Offgerm
public import Cont.Alone

/-! **No germ becomes a row beside a sender.** The germ of a ripe germ cell of z holds the five rows around z. One claim of a base o less
than two rows from z, 2700 Q upper dwells before that date, contradicts this. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z o k i : ℤ} {a N n m h : ℕ}

theorem no_germ_at (sites : ∀ l : ℤ, -2*(j.s.Q:ℤ) ≤ l → l < 3*j.s.Q → Site j (pt j z l) a N) (hN : h ≤ N)
    (k0 : 0 ≤ k) (kQ : k < j.s.Q) (rp : ripeAt j z k (date a h)) (n1 : z ≤ pt j o i+2*((j.s.Q:ℤ)*j.s.B)) (n2 : pt j o i < z+3*((j.s.Q:ℤ)*j.s.B))
    (c : claim j o i (date a m)) (mh : m+2700*(j.s.Q*highN j.s) ≤ h) (close : h ≤ m+1300000000000*(j.s.Q*highN j.s)) :
    ¬seedAt j (pt j z k) (date a h) := by
  intro sd
  have b : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have ad : rawAt j (pt j z k) (date a h) = k := by
    have g := rp.2.2 sd
    have e := rp.1.2
    rwa [Int.emod_eq_of_lt g.1 g.2] at e
  obtain ⟨l,hl⟩ : ∃ l, l = (pt j o i-z)/(j.s.B:ℤ) := ⟨_,rfl⟩
  have d1 := Int.emod_add_mul_ediv (pt j o i-z) (j.s.B:ℤ)
  have d2 := Int.emod_nonneg (pt j o i-z) b.ne'
  have d3 := Int.emod_lt_of_pos (pt j o i-z) b
  rw [← hl] at d1
  generalize (pt j o i-z)%(j.s.B:ℤ) = r at d1 d2 d3
  have l0 : -2*(j.s.Q:ℤ) ≤ l := by
    by_contra! q
    have : (j.s.B:ℤ)*l ≤ (j.s.B:ℤ)*(-2*(j.s.Q:ℤ)-1) := mul_le_mul_of_nonneg_left (by omega) b.le
    nlinarith
  have lQ : l < 3*(j.s.Q:ℤ) := by
    by_contra! q
    have : (j.s.B:ℤ)*(3*(j.s.Q:ℤ)) ≤ (j.s.B:ℤ)*l := mul_le_mul_of_nonneg_left q b.le
    nlinarith
  have e (q : ℕ) : date (a+m) q = date a (m+q) := date_shift ..
  have eh : date (a+m) (h-m) = date a h := by rw [e]; congr 1; omega
  have g := germ_line (a := a+m) (N := h-m) (n := h-m) (m := 0) (l := l) (fun l l0 lQ => by
      have S := sites l l0 lQ
      exact ⟨S.fund,by have := S.warm; omega,fun y hy v lo hi => S.tests y hy v
        ((date_le.mpr (Nat.zero_le _)).trans ((show date a (m+0) = date (a+m) 0 from (e 0).symm).le.trans lo))
        (hi.trans (by rw [eh]; exact date_le.mpr hN))⟩)
    (by omega) le_rfl (by rw [eh]; exact sd) (by rw [eh]; exact ad) (by
      have := rp.2.1
      have := (stages j.s).1
      rw [eh]; omega) (by omega) (by omega) (by omega) l0 lQ
  have e0 : date (a+m) 0 = date a m := by rw [e,Nat.add_zero]
  rw [e0] at g
  have g1 : (j.A.F (j.A.h (pt j z l) (date a m))).kind = .germ := g.1
  have c1 : (j.A.F (j.A.h (pt j o i) (date a m))).kind = .member := c.1
  have same := live_apart (x := pt j o i) (y := pt j z l) (t := date a m) (by rw [c1]; trivial)
    (by rw [g1]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩) (by
      have : pt j o i-pt j z l = r := by
        have : pt j z l = z+l*j.s.B := rfl
        rw [this]; linarith
      rw [this,abs_of_nonneg d2]; exact d3)
  rw [same,g1] at c1
  exact Kind.noConfusion c1

/-- As `no_germ_at`, for a base less than two bodies from z. -/
theorem no_germ (sites : ∀ l : ℤ, -2*(j.s.Q:ℤ) ≤ l → l < 3*j.s.Q → Site j (pt j z l) a N) (hN : h ≤ N)
    (k0 : 0 ≤ k) (kQ : k < j.s.Q) (rp : ripeAt j z k (date a h)) (near : |o-z| < 2*((j.s.Q:ℤ)*j.s.B))
    (c : claim j o i (date a m)) (mh : m+2700*(j.s.Q*highN j.s) ≤ h) (close : h ≤ m+1300000000000*(j.s.Q*highN j.s)) :
    ¬seedAt j (pt j z k) (date a h) := by
  have cr := claim_range c
  obtain ⟨n1,n2⟩ := abs_lt.mp near
  have b : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have pe : pt j o i = o+i*j.s.B := rfl
  have i1 : 0 ≤ i*(j.s.B:ℤ) := mul_nonneg cr.1 b.le
  have i2 : i*(j.s.B:ℤ) ≤ ((j.s.Q:ℤ)-1)*j.s.B := mul_le_mul_of_nonneg_right (by omega) b.le
  exact no_germ_at sites hN k0 kQ rp (by linarith) (by linarith) c mh close

end
end Gacs.Paper.SteadyBirth
