module

public import Gacs.Paper.Gap15.ClockPriorLink

/-! G · §16.4 → §20.2. An old clock strictly before Cut can pay its next read with a decrement, an age advance or an actual blocking link, including when other pitches have already crossed. -/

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


theorem prior_move
    (st : Seven.nextSwitch j.h x w v) (lag : v ≤ w+j.s.high)
    (start : w ≤ u) (wait : u+j.s.low/4 ≤ v) (near : v ≤ u+j.s.high)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (now : j.priorCell o a ⟨x,v⟩)
    (old : j.priorCell o a ⟨x,w⟩)
    (price : splitBalance j.r j.h b ⟨x,w⟩ (j.calls x w))
    (free : (headAt j.r j.h ⟨x,w⟩).frozen.val = 0)
    (read : ∀ y, j.priorCell o a ⟨y,u⟩ → splitBalance j.r j.h b ⟨y,u⟩ 0)
    (begun : a ≤ w) (young : (headAt j.r j.h ⟨x,w⟩).age.val < j.s.U-1) :
    splitBalance j.r j.h b ⟨x,v⟩ (j.calls x v) := by
  have pos : 0 < j.s.low := (limits j.s).2.2.1
  have early : u < v := (lt_add_of_pos_right _ (by positivity : 0 < j.s.low/4)).trans_le wait
  have eq := throughout j.ground.regular.right st start early
  obtain ⟨head,count,ag,rad⟩ := j.data_eq eq 0
  have valid : eligible (headAt j.r j.h ⟨x,u⟩)
      (noSplitWait (Control.cells (j.inputAt x u))) := by
    rw [head]
    exact ⟨old.1.1,free,.inl (j.prior_age old begun),young,old.2.1⟩
  obtain ⟨_,stay,kind⟩ := j.running_step 0 act valid now.1
  have dist := stay.trans rad
  rcases kind with ⟨same,c⟩|⟨next,c⟩|⟨same,c,y,place,line⟩
  · apply price.count lag (same.trans ag) dist
    have next : (headAt j.r j.h ⟨x,v⟩).age.val < j.s.U-1 := by
      have eq := same.trans ag
      simp only [age,zero_mul,add_zero] at eq
      exact eq.trans_lt young
    rw [cutCalls_young _ next,cutCalls_young _ young]
    exact c.trans_eq count
  · rw [ag] at next
    exact price.tick lag (march_range _).1 next dist c
  apply j.prior_link now wait near _ place (j.calm_link place valid.2.2.2 line) c (read _)
  unfold DelayLink at line ⊢
  rw [same,stay]
  exact line

end Stage

end
end Gacs.Paper.Frontier
