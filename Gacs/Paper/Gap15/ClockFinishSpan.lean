module

public import Gacs.Paper.Gap15.ClockTwoBands

/-! G · §16.4 → §20.2. A late clock, the clear region and a structurally intact colony through Finish supply all pitch guards. Every member lies in one of two separated age bands. No march or vote postcondition is assumed. -/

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


open Fifteen Gap15

structure FinishSpan (o : ℤ) (a b : Time) (k : ℕ) : Prop where
  room : Lift21.wideEnough ≤ j.s.plan.R
  prefixRow : j.BodyStrip o a b k
  endAt : EarlyStrip.margin j (nearEnd j.s a) = b
  high : ¬j.belowAt o k b
  dry : j.clearBand o a (splitEnd j.s b)
  stays : ∀ v ∈ Set.Icc b (splitEnd j.s b), Nineteen.cohort j.r j.h o v

namespace FinishSpan
variable {j : Stage p e} (fs : j.FinishSpan o a b k)

theorem end_later (s : Level) (b : Time) : b ≤ splitEnd s b := le_self_add

include fs

theorem cover : nearEnd j.s a + 2*j.s.high ≤ b := by
  apply le_trans _ fs.endAt.le
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_right (by norm_num) zero_le

omit fs in
theorem starts (j : Stage p e) (a : Time) : a+j.s.high ≤ nearEnd j.s a := by
  refine le_trans ?_ (j.margin_inside a)
  apply add_le_add le_rfl
  simpa using (mul_le_mul_of_nonneg_right (show (1:Time) ≤ 2820 by norm_num)
    (zero_le : (0:Time) ≤ j.s.high))

theorem before : a ≤ b := by
  exact le_self_add.trans ((starts j a).trans (le_self_add.trans fs.cover))

theorem intact : j.Intact o (nearEnd j.s a) (splitEnd j.s b) := by
  have aq : a ≤ nearEnd j.s a := le_self_add.trans (starts j a)
  refine ⟨fun z m t l h => fs.dry z m t (aq.trans_lt l) h,
    j.pitch_dry fs.dry (starts j a) ((le_self_add.trans fs.cover).trans le_self_add) ?_,?_⟩
  · intro v d l
    exact fs.prefixRow.rows _ ⟨aq.trans d.1,l.le.trans fs.cover⟩
  intro v d
  rcases le_total v b with l|l
  · exact (fs.prefixRow.rows _ ⟨aq.trans d.1,l⟩).cohort
  exact fs.stays _ ⟨l,d.2⟩

theorem old (on : n < j.s.Q) :
    j.s.U ≤ (stateRow j.r j.h o b n).age.val + 2*j.s.Q := by
  have i := Nat.lt_of_succ_lt fs.prefixRow.inside.2
  have move := pitch_distance (n := j.s.Q) (fs.prefixRow.rows b ⟨fs.before,le_rfl⟩).2.1
    on k i (by omega) (by omega)
  have h := fs.high
  unfold belowAt at h
  omega

theorem body (on : n < j.s.Q) (lo : b ≤ u) (h : u ≤ v)
    (hi : v ≤ splitEnd j.s b) :
    MemberRun j.A (Nineteen.place j.s o n) u v :=
  ⟨j.ground,h,fun l g => ((fs.stays l ⟨lo.trans g.1,g.2.trans hi⟩).2 n on).2,
    fun _ g => fs.intact.safe _ on _ ⟨(le_self_add.trans fs.cover).trans (lo.trans g.1),
      g.2.trans hi⟩⟩

theorem edge (on : n < j.s.Q) (lo : b ≤ v) (hi : v ≤ splitEnd j.s b) :
    edgeAge (newRange j.s-2) (stateRow j.r j.h o v n).age := by
  have h := j.edge_drift (fs.body on le_rfl lo hi) hi (k := 2*j.s.Q) (.inr (fs.old on))
  change edgeAge _ (stateRow j.r j.h o v n).age at h
  have q := (stages j.s).1
  unfold edgeAge newRange splitSpan at *
  omega

end FinishSpan


end Stage

end
end Gacs.Paper.Frontier
