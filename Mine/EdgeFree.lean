module

public import Mine.NearEdge
public import Gacs.Paper.S17.Unbarred

/-! Near an end no recipient waits for its far side. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable [Gacs.Paper.Frontier.Shift]
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {x z o : ℤ} {i m n k : ℕ}
  {a b c g t u v w : Time} {r : Rims j.s}

namespace Urgent
variable (q : e.Urgent i v a b)
include q

omit q in
theorem _root_.Gacs.Paper.Frontier.Stage.member_inner {y : ℤ} {u : Time} (m : member j.A y u) :
    0 ≤ (j.data y u).core.val.addr.val ∧ (j.data y u).core.val.addr.val < (j.s.Q:ℤ) := by
  have h := Control.legal_actor (j.cell (j.h y u))
  unfold Twelve.legal at h
  have k : ((Control.actor (j.cell (j.h y u))).toHead).kind = .member := m
  simp only [k] at h
  exact h

omit q in
theorem _root_.Gacs.Paper.Frontier.Stage.seat_cases {D Q B : ℤ} (pos : 0 < B)
    (h : D*B = 0 ∨ D*B+Q*B ≤ 0 ∨ Q*B ≤ D*B) : D = 0 ∨ D+Q ≤ 0 ∨ Q ≤ D := by
  rcases h with h|h|h
  · exact .inl ((mul_eq_zero.mp h).resolve_right pos.ne')
  · right; left
    rw [←add_mul] at h
    exact le_of_mul_le_mul_right (by rwa [zero_mul]) pos
  exact .inr (.inr (le_of_mul_le_mul_right h pos))

/-- Near an end no recipient waits for its far side: 43 marked pitches do not fit between it and the end. -/
theorem edge_free (_f : funded j.s) (near : r.R ≤ 43 ∨ j.s.Q ≤ r.L+43) (clean : j.Swept e.y r g c)
    (l : r.L ≤ n) (h : n < r.R) (warm : v+20*j.s.high ≤ g) (last : c ≤ v+60000000*j.s.high)
    (late : g+200*j.s.high ≤ t) (gt : g ≤ t) (stop : t ≤ c) :
    ¬barred (localView j.portal j.h (Seventeen.baseAt j.A e.y n) t) (!r.rightward) := by
  intro bad
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have on : n < j.s.Q := h.trans_le r.inside
  have zero : (0:Time) ≤ j.s.high := zero_le
  obtain ⟨mem,_,_,_,legal,_⟩ := barred_far bad
  have inner := member_inner mem
  have seat := clean t ⟨gt,stop⟩ n l h _ (by
    rw [add_sub_cancel_left]
    change |sign r.rightward*(j.s.B:ℤ)| ≤ _
    cases r.rightward <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false,neg_mul,one_mul,abs_neg] <;>
      · rw [abs_of_pos pos]; omega) mem
  change Seventeen.baseAt j.A e.y n+sign r.rightward*(j.s.B:ℤ)-
      (j.data (Seventeen.baseAt j.A e.y n+sign r.rightward*j.A.M.B) t).core.val.addr.val*j.s.B = e.y ∨
    Seventeen.baseAt j.A e.y n+sign r.rightward*(j.s.B:ℤ)-
      (j.data (Seventeen.baseAt j.A e.y n+sign r.rightward*j.A.M.B) t).core.val.addr.val*j.s.B+(j.s.Q:ℤ)*j.s.B ≤ e.y ∨
    e.y+(j.s.Q:ℤ)*j.s.B ≤ Seventeen.baseAt j.A e.y n+sign r.rightward*(j.s.B:ℤ)-
      (j.data (Seventeen.baseAt j.A e.y n+sign r.rightward*j.A.M.B) t).core.val.addr.val*j.s.B at seat
  have run (N : ℕ) (small : N ≤ 42) (inside : ∀ m < N, 0 ≤ (n:ℤ)+((m+1:ℕ):ℤ)*sign r.rightward ∧
      (n:ℤ)+((m+1:ℕ):ℤ)*sign r.rightward < j.s.Q) :
      0 ≤ (j.data (Seventeen.baseAt j.A e.y n+sign r.rightward*j.A.M.B) t).core.val.addr.val+N*sign r.rightward ∧
        (j.data (Seventeen.baseAt j.A e.y n+sign r.rightward*j.A.M.B) t).core.val.addr.val+N*sign r.rightward <
          (j.s.Q:ℤ) := by
    have span : (N:Time)*(2*j.A.M.P.upper) ≤ 84*j.s.high := by
      have : (N:Time) ≤ 42 := by exact_mod_cast small
      calc (N:Time)*(2*j.A.M.P.upper) ≤ 42*(2*j.A.M.P.upper) := mul_le_mul_of_nonneg_right this zero_le
        _ = 84*j.s.high := by change 42*(2*j.s.high) = _; ring
    obtain ⟨u,_,_,live,_,site,_⟩ := barred_run (n:=N) bad small (fun m hm u hu ut => by
        have near₀ : t ≤ u+84*j.s.high := by
          refine hu.trans (add_le_add_right (le_trans (mul_le_mul_of_nonneg_right ?_ zero_le) span) _)
          exact_mod_cast hm.le
        have gu : g ≤ u := by
          refine le_of_add_le_add_right (a:=84*j.s.high) (le_trans ?_ near₀)
          exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero) _).trans late
        obtain ⟨low,high⟩ := inside m hm
        have a₁ := mul_nonneg low pos.le
        have a₂ := mul_le_mul_of_nonneg_right high.le pos.le
        have eq : Seventeen.baseAt j.A e.y n+((m+1:ℕ):ℤ)*(sign r.rightward*j.A.M.B) =
            e.y+((n:ℤ)+((m+1:ℕ):ℤ)*sign r.rightward)*j.s.B := by
          change e.y+(n:ℤ)*j.s.B+((m+1:ℕ):ℤ)*(sign r.rightward*j.s.B) = _
          ring
        rw [eq]
        refine q.near_viewed (by omega) ?_ ⟨warm.trans gu,(ut.trans stop).trans last⟩
        rw [add_mul (j.s.Q:ℤ)]
        omega)
      (by
        have : ((N:Time)+1)*(2*j.A.M.P.upper) ≤ 200*j.s.high := by
          rw [add_mul,one_mul]
          refine (add_le_add_left span _).trans (le_trans (le_of_eq (?_ : _ = 86*j.s.high))
            (mul_le_mul_of_nonneg_right (by norm_num) zero))
          change 84*j.s.high+2*j.s.high = _
          ring
        exact this.trans (le_add_self.trans late))
    rw [←site]
    exact member_inner live
  generalize (j.data (Seventeen.baseAt j.A e.y n+sign r.rightward*j.A.M.B) t).core.val.addr.val = G at inner legal seat run
  have cut : (n:ℤ)+sign r.rightward-G = 0 ∨ (n:ℤ)+sign r.rightward-G+j.s.Q ≤ 0 ∨
      (j.s.Q:ℤ) ≤ (n:ℤ)+sign r.rightward-G := by
    refine seat_cases pos ?_
    have eq : ((n:ℤ)+sign r.rightward-G)*j.s.B =
        Seventeen.baseAt j.A e.y n+sign r.rightward*(j.s.B:ℤ)-G*j.s.B-e.y := by
      change _ = e.y+(n:ℤ)*j.s.B+sign r.rightward*(j.s.B:ℤ)-G*j.s.B-e.y
      ring
    rw [eq]
    omega
  have c₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  have wide := r.le
  unfold innerAddr at legal
  rcases near with left|right
  · have way : r.rightward = false := by
      unfold Rims.rightward delta
      rw [ite_eq_right (by omega)]
    rw [way] at cut legal run
    simp only [sign,Bool.false_eq_true,ite_false] at cut legal run
    rcases cut with own|other|other
    · have := run n (by omega) (fun m hm => by constructor <;> push_cast <;> omega)
      omega
    · omega
    omega
  have way : r.rightward = true := by
    unfold Rims.rightward delta
    rw [ite_eq_left (by omega)]
  rw [way] at cut legal run
  simp only [sign,ite_true] at cut legal run
  rcases cut with own|other|other
  · have := run (j.s.Q-n-1) (by omega) (fun m hm => by constructor <;> push_cast <;> omega)
    omega
  · omega
  omega
end Urgent
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.edge_free
