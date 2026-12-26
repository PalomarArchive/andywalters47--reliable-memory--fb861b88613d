module

public import Cont.Rivalshore

/-! **A base beside a held seat is bare.** A growth cell toward the right, short of the end of its growth ages, stands at y, less than a pitch from the pitch l of the
base z. As long as it stands there, z has no whole row and no late conversion with a full arm (`turning`). So z is bare after the time of one search. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {y z l : ℤ} {a N n s e : ℕ} {t : Time} {D : Bool}

/-- A growth cell to the right short of the last growth age. -/
def seated (j : Stage p d) (y : ℤ) (t : Time) : Prop :=
  j.M.L.present (j.h y t) ∧ (j.data y t).kind = .growth true ∧ (j.data y t).core.val.age.val ≤ stopAt j.s

/-- The seat is no cell of a converting or whole row. -/
theorem seated.not_mixed (S : seated j y t) (near : |y-pt j z l| < (j.s.B:ℤ)) : ¬mixedAt j z D l t := fun M => by
  have e := present_apart S.1 (live_present (mixed_live M)) near
  unfold mixedAt armAt claim member Stage.markAt atCell at M
  rw [← e] at M
  rcases M with ⟨m1,_,m3⟩|⟨m1,_⟩
  · exact absurd S.2.2 (not_le.mpr m3)
  · exact Kind.noConfusion (S.2.1.symm.trans m1)

variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}

/-- **The base beside a held seat is bare** from one search after the first date of the seat on. -/
theorem Clean.bare_beside (C : Clean j z a N) (wide : 160000000000000000 ≤ j.s.Q) (l0 : 0 ≤ l) (lQ : l < j.s.Q)
    (near : |y-pt j z l| < (j.s.B:ℤ)) (seat : ∀ n, s ≤ n → n ≤ e → seated j y (date a n)) (eN : e ≤ N)
    (conv : ∀ (h : ℕ) (k : ℤ), 0 ≤ k → k < j.s.Q → ripeAt j z k (date a h) → s ≤ h → h ≤ e → turning j z a h)
    (late : 5000*(j.s.Q*highN j.s) ≤ s) :
    ∀ n, s+533*(j.s.Q*highN j.s)+highN j.s+warmup j+Window.seekN j ≤ n → n ≤ e → bare j z (date a n) := by
  intro n n1 n2
  have H := highN_pos j
  have two := (stages j.s).1
  have HX : highN j.s ≤ j.s.Q*highN j.s := Nat.le_mul_of_pos_left _ (by omega)
  have P : Clean j z a n := by have := C.part (m := 0) (n := n) (by omega); rwa [Nat.add_zero] at this
  -- without a hot date from s on the search ends in a whole row or a bare base
  obtain ⟨s',hs'⟩ : ∃ s', s' = s+533*(j.s.Q*highN j.s) := ⟨_,rfl⟩
  have calm (no : ∀ i, s' ≤ i → i ≤ n → ¬hot j z a i) : bare j z (date a n) := by
    have ed (i : ℕ) : date (a+s') i = date a (s'+i) := date_shift ..
    have P : Clean j z (a+s') (n-s') := C.part (by omega)
    obtain ⟨q,q1,q2,c⟩ := P.after (S := 0) (m := highN j.s) wide (Nat.zero_le _) le_rfl (by omega) fun i iN _ h => by
      refine no (s'+i) (by omega) (by omega) ?_
      unfold hot at h ⊢
      rwa [ed] at h
    rcases c with c|c
    · have w := (c q le_rfl le_rfl).upright l l0 lQ
      rw [ed] at w
      exact ((seat (s'+q) (by omega) (by omega)).not_mixed (D := true) near (.inr w)).elim
    · have w := c (n-s') (by omega) le_rfl
      rwa [ed,show s'+(n-s') = n by omega] at w
  -- a hot date after s would be one of cells which are not ripe
  rcases last_hot g (j := j) (z := z) (a := a) n with no|⟨h,hn,on,last⟩
  · exact calm fun i _ iN => no i iN
  by_cases hs : s' ≤ h
  · refine P.bare_off g hn on last (fun k k0 kQ r => ?_) (by omega) n (by omega) le_rfl
    obtain ⟨D,q,h1,h2,_,F⟩ := conv h k k0 kQ r (by omega) (by omega)
    exact (seat (h-533*(j.s.Q*highN j.s)) (by omega) (by omega)).not_mixed near (F l l0 lQ _ (by omega) (by omega))
  · exact calm fun i i1 iN => last i (by omega) iN

end
end Gacs.Paper.SteadyBirth
