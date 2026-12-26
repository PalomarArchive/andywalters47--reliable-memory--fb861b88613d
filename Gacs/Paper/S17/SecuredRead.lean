module

public import Gacs.Paper.S17.HalfCut

/-! §20.2. The protected half-interval pays the full §10.16 guard on all Q pitches. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

namespace DateProof

/-- All guard windows for any pitch of the actual body fit in the
short support, including the backward four and forward three dwells. -/
theorem half_guard (safe : secured s L h x b)
    {M : Ten.Rob L.S L.D} (same : M.L = L.L) (width : M.B = s.B)
    (large : M.P.upper = s.high) {k : ℕ} (loc : k < s.Q)
    (start : b+19*s.high ≤ t) (room : t+3*s.high ≤ b+halfRead s) :
    guard M h (Nineteen.place s x k) t true := by
  intro a at_t cost u active
  rintro ⟨y,side,hit⟩
  rw [same] at hit
  rw [large] at cost
  rw [large,Ten.active] at active
  rw [width,Ten.in_I] at side
  simp only [ite_true] at side
  refine safe u ?_ ((active.2.trans (add_le_add_left at_t _)).trans room)
    ⟨y,test_band loc (y:=Nineteen.place s x k) (by simp) ?_,hit⟩
  · have q := start.trans_lt (cost.trans_lt (add_lt_add_left active.1 _))
    rw [add_assoc,← add_mul] at q
    suffices h₀ : b+15*s.high+4*s.high < u+4*s.high from lt_of_add_lt_add_right h₀
    rw [add_assoc,← add_mul]
    norm_num at q ⊢
    exact q
  · rw [abs_eq_max_neg]
    omega

end DateProof

end
end Gacs.Paper.Frontier
