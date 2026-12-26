module

public import Gacs.Paper.S19.DirectWindows
public import Gacs.Paper.S14.Tests

/-! §20.2. Preserve the actual lower dwell clock through a selected uninjured observation. -/

@[expose] public section

namespace Gacs.Paper.Nineteen
open MeasureTheory Eleven SelfOrg Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer} {r : Reader s L A} {h : History ℤ L.S}
    {x y z : ℤ} {a b t u v : Time}

/-- A direct upper reserve pays the wider lower waiting test. -/
theorem reserve.wider (w : reserve s L h x t) :
    Ten.clear L.L s.B s.high h x t true := by
  rintro a ⟨l,k⟩ ⟨y,hit,damage⟩
  apply w a (l.trans_le (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 56000001) zero_le) _)) k
  refine ⟨y,test_band (s:=s) (x:=x) (i:=0) (by have := (stages s).1;omega)
    (y:=x) (by simp [place]) ?_,damage⟩
  rw [Ten.in_I] at hit
  simp only [ite_true] at hit
  rw [abs_eq_max_neg]
  omega

/-- At a protected occupied reading the most recent actual
center switch is strictly less than one upper period old. Only
a single upper direct guard is necessary for the unfinished wait. -/
theorem reserve.recent (w : reserve s L h x t)
    {M : Ten.Rob L.S L.D} (same : M.L = L.L) (width : M.B = s.B)
    (large : M.P.upper = s.high) (tests : Fourteen.passed M h)
    (on : L.L.present (h x t))
    (held : ∀ u, b ≤ u → u ≤ t → h x u = h x t) :
    t < b+s.high := by
  have pos := (limits s).2.2.1.trans_le (limits s).2.2.2.1
  by_contra! stale
  obtain ⟨a,e⟩ := exists_add_of_le (show s.high ≤ t from le_add_self.trans stale)
  rw [add_comm] at e
  have ab : b ≤ a := le_of_add_le_add_right (stale.trans_eq e)
  have at₀ : a ≤ t := le_self_add.trans_eq e.symm
  apply tests x a .trans (by simp)
  · rw [same,width,large]
    rintro z ⟨l,r⟩ ⟨y,hit,damage⟩
    apply w z _ (r.trans (add_le_add_left at₀ _))
    · refine ⟨y,test_band (s:=s) (x:=x) (i:=0) (by have := (stages s).1;omega)
        (y:=x) (by simp [place]) ?_,damage⟩
      change y ∈ Ten.I s.B x true at hit
      rw [Ten.in_I] at hit
      simp only [ite_true] at hit
      rw [abs_eq_max_neg]
      omega
    rw [e]
    exact (add_lt_add_left l s.high).trans_le (by
      rw [add_assoc,show 2*s.high+s.high = 3*s.high by ring]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  apply Ten.long_central
  rw [same]
  unfold Ten.long
  rw [large]
  have lo : a < a+2*s.high := lt_add_of_pos_right _ (by positivity)
  have hi : t ≤ a+3*s.high := by
    rw [e]
    exact add_le_add_right (by simpa using (mul_le_mul_of_nonneg_right
      (show (1:Time) ≤ 3 by norm_num) (zero_le : 0 ≤ s.high))) _
  refine ⟨a,t,le_rfl,⟨lo,le_self_add⟩,⟨lo.trans_le (add_le_add_left at₀ _),hi⟩,
    (held _ ab at₀).symm ▸ on,e.ge,?_⟩
  rintro ⟨u,lo,hi,rfl|⟨z,prior,change⟩⟩
  · exact lo.not_ge zero_le
  have ref : leftValue h x u (h x t) :=
    ⟨a,lo,fun _ l k => held _ (ab.trans l.le) (k.le.trans hi)⟩
  exact change ((held u (ab.trans lo.le) hi).trans (left_unique ref prior))

end
end Gacs.Paper.Nineteen
