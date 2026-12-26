module

public import Cont.Turnhot
public import Cont.Alone
public import Cont.Newrow

/-! **A growth cell from the left at the last age makes the target stand.** The full arm before it is followed back to the date at
which its last cell was born, or to the date `low_date`. There one cell is far below the last ages, so the new row is recent. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

theorem fresh_part {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a r n : ℕ} (f : fresh j z a (r+n)) : fresh j z (a+r) n :=
  ⟨whole_shift.mpr f.row,fun k k0 kQ => by rw [date_shift]; exact f.young k k0 kQ,by rw [date_shift]; exact f.low⟩

variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {x o z k : ℤ} {T lo lo' : Time} {a N h : ℕ}

/-- **A growth cell at the last age gives a captured row with a newborn letter.** No guard is needed. -/
theorem Clean.hot_present {D : Bool} {u : ℕ}
    (P : Clean j o a N) (A : armSites j o a N) (dry : j.rimClear o lo (date a N)) (l : lo+j.s.high < date a 0)
    (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q) (ez : z = pt j o (sign D*j.s.Q)) (Ta : Tame j z (a+u) (N-u) D) (uh : u+1000*(j.s.Q*highN j.s) ≤ h) (C : Clean j z a N)
    (dr : dryRow j z lo' (date a N)) (back : lo'+attribSpan j.s+400*j.s.high ≤ date a 0) (warm : 2*j.s.high ≤ lo')
    (size : N ≤ 5000000000000000*(j.s.Q*lowN j.s)) (O : Order j z a N D)
    (late : bareN j+1000*(j.s.Q*highN j.s) ≤ h) (hN : h+600*(j.s.Q*highN j.s) ≤ N)
    (beside : ∀ z', z' ≠ z → |z'-z| < (j.s.Q:ℤ)*j.s.B → Clean j z' a N) (k0 : 0 ≤ k) (kQ : k < j.s.Q)
    (on : arm j (pt j z k) (date a h)) (ng : ¬seedAt j (pt j z k) (date a h)) (ad : rawAt j (pt j z k) (date a h) = k+sign D*j.s.Q)
    (last : ageOf j (pt j z k) (date a h) = j.s.U-1) :
    ∃ c, date a h ≤ c+((533*(j.s.Q*highN j.s):ℕ):Time) ∧ c ≤ date a (h+600*(j.s.Q*highN j.s)) ∧ captures j.r j.h z c ∧ firstWord j z c := by
  have Q1 := (stages j.s).1
  have H1 : 1 ≤ highN j.s := (low_pos j.s).trans_le (low_high j.s)
  obtain ⟨s,run,aims,k₁,k10,k1Q,low₁⟩ := P.hot_run A dry l K wide ez C late (by omega) k0 kQ on ng ad last
  have al : alone j z (a+(h-1000*(j.s.Q*highN j.s))) (1600*(j.s.Q*highN j.s)) := fun z' ne near k n nN c => by
    obtain ⟨r,hr⟩ : ∃ r, r = h-1000*(j.s.Q*highN j.s)-99000000000*(j.s.Q*highN j.s) := ⟨_,rfl⟩
    have C3 : Clean j z' (a+r) (99000001600*(j.s.Q*highN j.s)) := (beside z' ne near).part (by omega)
    have b := C3.beside_full wide ne near (by unfold reachN; omega) (by omega) (fun m mM l l0 lQ => by
      rw [date_shift]
      exact aims (r+m) (by omega) (by omega) l l0 lQ) (99000000000*(j.s.Q*highN j.s)+n) (by omega) (by omega) k
    rw [date_shift] at b c
    rw [show r+(99000000000*(j.s.Q*highN j.s)+n) = h-1000*(j.s.Q*highN j.s)+n by omega] at b
    exact b c
  obtain ⟨q,q1,q2,early,⟨i₀,y0,yQ,held⟩,fr,mix⟩ := P.hot_fresh A dry l K wide ez Ta uh C size O late hN al k0 kQ on ng ad last
  have big := Nat.mul_le_mul_right (highN j.s) wide
  obtain ⟨X,hX⟩ : ∃ X, X = j.s.Q*highN j.s := ⟨_,rfl⟩
  have sd : settleDwells j.s ≤ 900000000000 := Nat.min_le_left _ _
  have sd' := Nat.mul_le_mul_right (highN j.s) sd
  have eX : 2*j.s.Q*highN j.s = 2*X := by rw [hX]; ring
  have nx : 1200*X ≤ highN j.s.next := by
    rw [hX,high_next]
    have := (period_size P.fund K).1
    have : 1200*j.s.Q ≤ 132*j.s.U+j.s.plan.R*j.s.Q := by omega
    calc 1200*(j.s.Q*highN j.s) = highN j.s*(1200*j.s.Q) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  rw [← hX] at late hN run aims q1 q2 early held mix big ⊢
  have arms : ∀ i, s ≤ i → i+533*X ≤ h → ∀ k : ℤ, 0 ≤ k → k < j.s.Q → arm j (pt j z k) (date a i) := fun i i1 i2 k k0 kQ =>
    (aims i i1 i2 k k0 kQ).1
  have eD (i : ℕ) : date (a+s) i = date a (s+i) := date_shift ..
  have C1 : Clean j z (a+s) (N-s) := C.part (by omega)
  have hc (r : ℕ) : (r:Time)*j.s.high = ((r*highN j.s:ℕ):Time) := by push_cast; rw [high_cast]
  obtain ⟨n,hn⟩ : ∃ n, n = q-s+settleDwells j.s*highN j.s+highN j.s := ⟨_,rfl⟩
  have two : (2:Time)*j.s.high = ((2*highN j.s:ℕ):Time) := hc 2
  have key : ∃ c, date (a+s) (q-s) ≤ c ∧ c ≤ date (a+s) n ∧ captures j.r j.h z c ∧ firstWord j z c := by
    refine new_row_present (lo := lo') (N := N-s) (s₀ := 0) (m₀ := h-533*X-s) (q₁ := q-s) (q := q-s) (n := n)
      wide C1 (by omega) ?_ ?_ warm ?_ (by rw [eX]; omega) (by omega) (by omega) (by rw [← hX]; omega) ?_ (by rw [← hX]; omega) (by omega)
      ?_ ?_ ?_ ?_
    · intro y hy t t1 t2
      refine dr y hy t t1 (t2.trans ?_)
      rw [eD,show (3:Time)*j.s.high = ((3*highN j.s:ℕ):Time) from hc 3,← date_add]
      exact date_le.mpr (by omega)
    · rw [eD]
      exact back.trans (date_le.mpr (by omega))
    · intro i im y c
      rw [eD] at c
      have r := claim_range c
      exact (arms (s+i) (by omega) (by omega) y r.1 r.2).2 c.1
    · rw [eD,eD]
      refine (date_le.mpr (show s+n ≤ s+(h-533*X-s)+highN j.s.next by omega)).trans ?_
      rw [date_add a (s+(h-533*X-s)) (highN j.s.next),high_cast]
    · intro D' M
      have x := (M k₁.toNat (by omega)).1.age
      rw [eD,Nat.add_zero] at x
      have e : pt j z ((k₁.toNat:ℕ):ℤ) = pt j z k₁ := by
        have : ((k₁.toNat:ℕ):ℤ) = k₁ := Int.toNat_of_nonneg k10
        rw [this]
      change j.s.U-1 ≤ ageOf j (pt j z ((k₁.toNat:ℕ):ℤ)) (date a s)+12000*j.s.Q at x
      rw [e] at x
      change j.s.U-1 ≤ ageOf j (pt j z k₁) (date a s)+12000*j.s.Q at x
      have g := grow_place P.fund
      have g2 : stopAt j.s = j.s.U-10200000000*j.s.Q := rfl
      omega
    · intro k k0 kQ i _ iN
      rw [eD]
      rcases le_total (s+i+533*X) h with c|c
      · exact (arms (s+i) (by omega) c k k0 kQ).1
      · rcases mix k k0 kQ (s+i) (by omega) (by omega) with x|x
        · exact x.arm.1
        · have : (j.data (pt j z k) (date a (s+i))).kind = .member := x.1
          rw [this]
          exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
    · refine ⟨i₀,y0,yQ,fun i _ iq => ?_⟩
      rw [eD]
      rcases le_total (s+i+1000*X) h with c|c
      · exact (arms (s+i) (by omega) (by omega) i₀ y0 yQ).2
      · exact (held (s+i) c (by omega)).arm.2
    · intro m m1 m2
      refine fresh_part ?_
      exact fr (s+m) (by omega) (by omega)
  obtain ⟨c,c1,c2,c3,c4⟩ := key
  rw [eD] at c1 c2
  refine ⟨c,le_trans ?_ (add_le_add_left c1 _),c2.trans (date_le.mpr (by omega)),c3,c4⟩
  rw [← date_add]
  exact date_le.mpr (by omega)

/-- **A growth cell at the last age makes the target stand.** -/
theorem Clean.hot_stands {D : Bool} {u : ℕ} (init : j.startBirth) (G : guarded j.r j.h x T true) (low : x-2*(j.s.next.B:ℤ) ≤ z)
    (high : z ≤ x+2*(j.s.next.B:ℤ)) (from₀ : T+((533*(j.s.Q*highN j.s):ℕ):Time) ≤ date a h)
    (to₀ : date a (h+600*(j.s.Q*highN j.s)) ≤ T+2*j.s.next.high)
    (P : Clean j o a N) (A : armSites j o a N) (dry : j.rimClear o lo (date a N)) (l : lo+j.s.high < date a 0)
    (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q) (ez : z = pt j o (sign D*j.s.Q)) (Ta : Tame j z (a+u) (N-u) D) (uh : u+1000*(j.s.Q*highN j.s) ≤ h) (C : Clean j z a N)
    (dr : dryRow j z lo' (date a N)) (back : lo'+attribSpan j.s+400*j.s.high ≤ date a 0) (warm : 2*j.s.high ≤ lo')
    (size : N ≤ 5000000000000000*(j.s.Q*lowN j.s)) (O : Order j z a N D)
    (late : bareN j+1000*(j.s.Q*highN j.s) ≤ h) (hN : h+600*(j.s.Q*highN j.s) ≤ N)
    (beside : ∀ z', z' ≠ z → |z'-z| < (j.s.Q:ℤ)*j.s.B → Clean j z' a N) (k0 : 0 ≤ k) (kQ : k < j.s.Q)
    (on : arm j (pt j z k) (date a h)) (ng : ¬seedAt j (pt j z k) (date a h)) (ad : rawAt j (pt j z k) (date a h) = k+sign D*j.s.Q)
    (last : ageOf j (pt j z k) (date a h) = j.s.U-1) :
    ∃ c, date a h ≤ c+((533*(j.s.Q*highN j.s):ℕ):Time) ∧ c ≤ date a (h+600*(j.s.Q*highN j.s)) ∧ captures j.r j.h z c ∧ standing j.r j.h z c := by
  obtain ⟨c,c1,c2,cap,on'⟩ := P.hot_present A dry l K wide ez Ta uh C dr back warm size O late hN beside k0 kQ on ng ad last
  exact ⟨c,c1,c2,cap,stands g cap on'.1 (visible init G low high (le_of_add_le_add_right (from₀.trans c1)) (c2.trans to₀))⟩

end
end Gacs.Paper.SteadyBirth
