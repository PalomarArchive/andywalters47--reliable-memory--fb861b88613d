module

public import Gacs.Paper.Gap15.RimBase

/-! §16.4. A fresh extension adjacent to a member cannot pass a frozen mark through an undamaged pitch. Only its own local window is inspected. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}
theorem rim_prior (dry : j.rimClear o a b) (near : j.rim o x) (deep : ¬j.fresh a v) (hi : v ≤ b)
    (now : resident j.r j.h o ⟨x,v⟩) (next : Seven.nextSwitch j.h x w v) :
    j.M.L.present (j.h x w) ∧ v ≤ w+j.s.high ∧ a+j.s.high < w := by
  obtain ⟨test,g⟩ := j.rim_view dry near deep hi v le_rfl
    (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))
  have old : j.M.L.present (j.h x w) := by
    rcases prior_live j.A j.ground test now.1 with ⟨z,_⟩|⟨x₀,d₀,h₀⟩
    · have pos := zero_le.trans_lt next.1
      exact False.elim (pos.ne' z)
    have interval : leftValue j.h x v (j.h x w) :=
      ⟨w,next.1,fun _ l u => throughout j.ground.regular.right next l.le u⟩
    rwa [left_unique interval d₀]
  have lag : v ≤ w+j.s.high :=
    Fourteen.upper j.ground.tests next old (arm_self _ g) j.ground.regular.right
  have bound : a+2*j.s.high < v := lt_of_not_ge deep
  rw [two_mul,← add_assoc] at bound
  exact ⟨old,lag,lt_of_add_lt_add_right (bound.trans_le lag)⟩

theorem cold_rim (dry : j.rimClear o a b) (near : j.rim o x) (deep : a+3*j.s.high < v) (hi : v ≤ b)
    (now : resident j.r j.h o ⟨x,v⟩) (out : (headAt j.r j.h ⟨x,v⟩).kind ≠ .member) :
    (headAt j.r j.h ⟨x,v⟩).frozen.val = 0 := by
  rw [show a+3*j.s.high = a+2*j.s.high+j.s.high by ring] at deep
  have late : ¬j.fresh a v := (le_self_add.trans_lt deep).not_ge
  obtain ⟨w,lt,rem,stamp⟩ := Gap15.recent_live j.ground
    (j.rim_view dry near late hi) now.1 (le_add_self.trans deep.le)
  obtain ⟨u,uv,sw,eq,last⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite x v
  have lag : v < u+j.s.high := rem.trans_le (add_le_add_left (last _ lt stamp) _)
  have pressure : a+2*j.s.high < u := lt_of_add_lt_add_right (deep.trans lag)
  have same := (j.data_eq eq 0).1
  rw [same] at out ⊢
  have ru : resident j.r j.h o ⟨x,u⟩ := by simpa only [resident,same] using now
  obtain ⟨d,hw,next,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt pressure) sw
  have occ := (j.rim_prior dry near pressure.not_ge (uv.trans hi) ru next).1
  obtain ⟨_,g⟩ := j.rim_view dry near pressure.not_ge (uv.trans hi) u le_rfl
    (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))
  obtain ⟨z,_,_,_,eq,hit⟩ := observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite hw next occ g
  have act := j.physical _ _ _ hit
  by_cases s : (j.data x z).kind = .latent
  · exact (first_phase act s ru.1 ru.2.1 out).2
  have on : (j.data x z).kind ≠ .vac := by
    apply (p.present j.n _).mp
    change j.M.L.present (j.h x z)
    change j.h x z = j.h x d at eq
    rwa [eq]
  exact extension_cold act ⟨on,s⟩ ru.1 out


end Stage

end
end Gacs.Paper.Frontier

