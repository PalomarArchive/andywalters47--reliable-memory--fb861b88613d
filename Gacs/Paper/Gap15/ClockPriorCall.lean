module

public import Gacs.Paper.Gap15.ClockPriorRead

/-! G · §16.4 → §20.2. For an intact colony during Finish, every old commitment has either a continuing predecessor whose balance pays it or a real issuer whose balance pays a fresh extension. The surrounding row is allowed to straddle the cut. -/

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


structure Intact (o : ℤ) (a b : Time) : Prop where
  dry : j.clearBand o a b
  safe : j.pitchGuard o a b
  held : ∀ t ∈ Set.Icc a b, Nineteen.cohort j.r j.h o t

namespace Intact
variable {j : Stage p e} (strip : j.Intact o a b)

include strip

theorem prior_call (late : EarlyStrip.margin j a < v) (hi : v ≤ b)
    (stamp : switch j.h x w)
    (st : Seven.nextSwitch j.h x w v) (lag : v ≤ w+j.s.high)
    (start : w ≤ u) (wait : u+j.s.low/4 ≤ v) (near : v ≤ u+j.s.high)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (now : j.priorCell o a ⟨x,v⟩)
    (price : j.priorCell o a ⟨x,w⟩ → splitBalance j.r j.h t ⟨x,w⟩ (j.calls x w))
    (read : ∀ y, j.priorCell o a ⟨y,u⟩ → splitBalance j.r j.h t ⟨y,u⟩ 0) :
    splitBalance j.r j.h t ⟨x,v⟩ (j.calls x v) := by
  have deep := EarlyStrip.deep late
  have old := EarlyStrip.old late lag
  have begun : a ≤ w := le_self_add.trans old.le
  have limit := st.1.le.trans hi
  have carry (r : resident j.r j.h o ⟨x,w⟩)
      (k : calm (headAt j.r j.h ⟨x,w⟩)) :
      splitBalance j.r j.h t ⟨x,v⟩ (j.calls x v) := by
    have cold := j.cohort_cold strip.dry strip.safe strip.held old limit r
    have p := j.old_read st start wait act now r k cold
    have age : (headAt j.r j.h ⟨x,w⟩).age.val < j.s.U := Fin.isLt _
    by_cases h : (headAt j.r j.h ⟨x,w⟩).age.val < j.s.U-1
    · exact j.prior_move st lag start wait near act now p (price p) cold read begun h
    have top : (headAt j.r j.h ⟨x,w⟩).age.val = j.s.U-1 := by omega
    have pos : 0 < j.s.low := (limits j.s).2.2.1
    have uv : u < v := (lt_add_of_pos_right _ (by positivity : 0 < j.s.low/4)).trans_le wait
    have atU : u ∈ Set.Icc a b := ⟨begun.trans start,uv.le.trans hi⟩
    have ok : guard j.M j.h x u true := by
      obtain ⟨i,on,rfl⟩ := j.in_pitch r (k.body h)
      exact strip.safe i on u atU
    exact j.prior_cut st lag start wait near act (strip.held u atU) ok now p (price p) cold read begun top
  by_cases m : (headAt j.r j.h ⟨x,v⟩).kind = .member
  · obtain ⟨k,on,rfl⟩ := j.in_pitch now.1 m
    have row := strip.held w ⟨begun,limit⟩
    exact carry (j.cohort_resident row on) (.inr (row.2 k on).2)
  rcases (j.arm_back strip.dry deep hi now.1 m stamp st).2 with was|⟨off,_⟩
  · exact carry was.1 (.inl (was.2.2.trans_lt (now.2.1.resolve_right m)))
  have on := (j.late_prior strip.dry deep hi now.1 st).1
  have old : (j.data x w).kind = .latent :=
    by_contradiction fun n => off ⟨(p.present j.n _).mp on,n⟩
  have pos : 0 < j.s.low := (limits j.s).2.2.1
  have early : u < v := (lt_add_of_pos_right _ (by positivity : 0 < j.s.low/4)).trans_le wait
  have eq := throughout j.ground.regular.right st start early
  apply j.prior_birth now wait near act _ m read
  change j.h x u = j.h x w at eq
  unfold data
  rw [eq]; exact old

end Intact

end Stage

end
end Gacs.Paper.Frontier
