module

public import Gacs.Paper.Gap15.ClockChild
public import Gacs.Paper.Gap15.ClockThaw

/-! G · §16.4 → §20.2. Once even a split strip has been warm for 2817 H, no resident can have a Freeze pin. A continuing arm clears its pin and a fresh one now starts clear, so no assumption on their number or their dates enters. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ}

theorem cold_arm (dry : j.clearBand o a b) (deep : a+3*j.s.high < v) (hi : v ≤ b)
    (now : resident j.r j.h o ⟨x,v⟩) (out : (headAt j.r j.h ⟨x,v⟩).kind ≠ .member) :
    (headAt j.r j.h ⟨x,v⟩).frozen.val = 0 := by
  rw [show a+3*j.s.high = a+2*j.s.high+j.s.high by ring] at deep
  have late : ¬j.fresh a v := (le_self_add.trans_lt deep).not_ge
  obtain ⟨w,lt,rem,stamp⟩ := Gap15.recent_live j.ground
    (j.clear_view dry _ _ late hi now) now.1 (le_add_self.trans deep.le)
  obtain ⟨u,uv,sw,eq,last⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite x v
  have lag : v < u+j.s.high := rem.trans_le (add_le_add_left (last _ lt stamp) _)
  have pressure : a+2*j.s.high < u := lt_of_add_lt_add_right (deep.trans lag)
  have same := (j.data_eq eq 0).1
  rw [same] at out ⊢
  have ru : resident j.r j.h o ⟨x,u⟩ := by simpa only [resident,same] using now
  obtain ⟨d,hw,next,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt pressure) sw
  have occ := (j.late_prior dry pressure.not_ge (uv.trans hi) ru next).1
  obtain ⟨_,g⟩ := j.clear_view dry _ _ pressure.not_ge (uv.trans hi) ru u le_rfl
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

theorem cohort_cold (dry : j.clearBand o a b) (safe : j.pitchGuard o a b)
    (rows : ∀ t ∈ Set.Icc a b, Nineteen.cohort j.r j.h o t)
    (late : a+2817*j.s.high < v) (hi : v ≤ b)
    (now : resident j.r j.h o ⟨x,v⟩) :
    (headAt j.r j.h ⟨x,v⟩).frozen.val = 0 := by
  let z := v-2814*j.s.high
  rw [show a+2817*j.s.high = a+3*j.s.high+2814*j.s.high by ring] at late
  have eq : z+2814*j.s.high = v := tsub_add_cancel_of_le (le_add_self.trans late.le)
  have start : a+3*j.s.high < z := lt_of_add_lt_add_right (late.trans_eq eq.symm)
  have after : a ≤ z := le_self_add.trans start.le
  have segment : j.pitchGuard o z b :=
    fun k h t g => safe _ h _ ⟨after.trans g.1,g.2⟩
  have outside (y : ℤ) (t : Time) (date : t ∈ Set.Icc z v)
      (r : resident j.r j.h o ⟨y,t⟩)
      (out : (headAt j.r j.h ⟨y,t⟩).kind ≠ .member) :
      (headAt j.r j.h ⟨y,t⟩).frozen.val = 0 := by
    exact j.cold_arm dry (start.trans_le date.1) (date.2.trans hi) r out
  have off (side : Bool) : ¬shortPin side Twelve.reach (headAt j.r j.h ⟨x,v⟩).frozen :=
    j.row_pins (a:=z) (b:=v)
      (fun k p t q => segment k p t ⟨q.1,q.2.trans hi⟩)
      (fun t q => rows _ ⟨after.trans q.1,q.2.trans hi⟩) outside
      (by rw [j.pin_cost,eq]) le_rfl now
  exact Stage.thaw (off false) (off true)

theorem cold_all (dry : j.clearBand o a b) (safe : j.pitchGuard o a b)
    (rows : ∀ t ∈ Set.Icc a b, members j.r j.h o t)
    (late : a+2817*j.s.high < v) (hi : v ≤ b)
    (now : resident j.r j.h o ⟨x,v⟩) :
    (headAt j.r j.h ⟨x,v⟩).frozen.val = 0 :=
  j.cohort_cold dry safe (fun _ l => (rows _ l).cohort) late hi now

end Stage

end
end Gacs.Paper.Frontier
