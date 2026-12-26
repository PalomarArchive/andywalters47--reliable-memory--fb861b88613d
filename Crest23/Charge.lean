module

public import Crest23.Motion

/-! A balance is needed only after the first contact discount.
The induction decreases on switching time, including across enrollment. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.FirstBlock
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal Control
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 1400000
variable {p : Design} {e : ℝ} {j : Stage p e} {o x : ℤ}
    {a b t w u v base : Time}

/-- A cold old clock at positive output age cannot have just reset. -/
theorem cold_price (st : Seven.nextSwitch j.h x w v) (start : w ≤ u)
    (wait : u+j.s.low/4 ≤ v) (act : Control.Follows (j.inputAt x u) (j.data x v))
    (now : j.priorCell o a ⟨x,v⟩) (old : j.priorCell o a ⟨x,w⟩)
    (free : (headAt j.r j.h ⟨x,w⟩).frozen.val = 0) (begun : a ≤ w) :
    age j.r j.h ⟨x,w⟩ 0 ≤ age j.r j.h ⟨x,v⟩ 0 ∧
    radius j.r j.h ⟨x,w⟩ = radius j.r j.h ⟨x,v⟩ := by
  have pos : 0 < j.s.low := (limits j.s).2.2.1
  have early : u < v := (lt_add_of_pos_right _ (by positivity : 0 < j.s.low/4)).trans_le wait
  have eq := throughout j.ground.regular.right st start early
  obtain ⟨head,_,ag,rad⟩ := j.data_eq eq 0
  rw [←ag,←rad]
  by_cases young : (headAt j.r j.h ⟨x,w⟩).age.val < j.s.U-1
  · have valid : eligible (headAt j.r j.h ⟨x,u⟩)
        (noSplitWait (Control.cells (j.inputAt x u))) := by
      rw [head]
      exact ⟨old.1.1,free,.inl (j.prior_age old begun),young,old.2.1⟩
    obtain ⟨_,stay,kind⟩ := j.running_step 0 act valid now.1
    refine ⟨?_,stay.symm⟩
    rcases kind with ⟨same,_⟩|⟨next,_⟩|⟨same,_⟩ <;> omega
  have cap : (headAt j.r j.h ⟨x,w⟩).age.val < j.s.U := Fin.isLt _
  have top : (headAt j.r j.h ⟨x,w⟩).age.val = j.s.U-1 := by omega
  have l := old.2.1.body young
  have nz := (j.prior_age now (begun.trans st.1.le)).ne'
  rw [←head] at l free top
  obtain ⟨_,_,addr,time,_⟩ := old_edge act l nz now.1.1 free top
  exact ⟨(congrArg (fun t : Age j.s => t.val+0*j.s.U) time).le,
    congrArg (fun a : Address j.s => (a.val-center j.s).natAbs) addr⟩

variable (r : j.Intact o a b)

include r in
theorem consult (hi : v ≤ b) (now : j.priorCell o a ⟨x,v⟩)
    (large : high j a x v) (seen : Entry j o (EarlyStrip.margin j a) base x v)
    (paid : ∀ w, EarlyStrip.margin j a < w → w ≤ v → switch j.h x w →
      j.priorCell o a ⟨x,w⟩ → high j a x w → Entry j o (EarlyStrip.margin j a) base x w →
      splitBalance j.r j.h (bill j o (EarlyStrip.margin j a) base w) ⟨x,w⟩ (j.calls x w)) :
    splitBalance j.r j.h (bill j o (EarlyStrip.margin j a) base v) ⟨x,v⟩ 0 := by
  obtain ⟨t,F,tv,list,room⟩ := seen
  by_cases same : EarlyStrip.margin j a = v
  · have eq : t = v := le_antisymm tv (same.ge.trans list.start)
    subst t
    exact discount list room le_rfl le_self_add (by decide) le_rfl rfl
  have late := lt_of_le_of_ne (list.start.trans tv) same
  have early := EarlyStrip.deep late
  have g : a+2*j.s.high < v := lt_of_not_ge early
  rw [two_mul,← add_assoc] at g
  obtain ⟨_,lt,rem,stamp⟩ := Gap15.recent_live j.ground
    (j.clear_view r.dry _ _ early hi now.1) now.1.1 (le_add_self.trans g.le)
  obtain ⟨s,sv,sw,eq,last⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite x v
  have near : v < s+j.s.high := rem.trans_le (add_le_add_left (last _ lt stamp) _)
  rcases le_or_gt s t with st|ts
  · have value : j.h x v = j.h x t := by
      by_contra diff
      obtain ⟨l,tl,lv,hit⟩ := Thirteen.change_between j.ground.regular.right tv diff
      exact tl.not_ge ((last l lv hit).trans st)
    obtain ⟨_,_,age₀,rad⟩ := j.data_eq value 0
    exact discount list room tv (near.le.trans (add_le_add_left st _))
      (by decide) age₀.ge rad.symm
  obtain ⟨head,_,level,rad⟩ := j.data_eq eq 0
  have before : j.priorCell o a ⟨x,s⟩ := by
    refine ⟨?_,?_,now.2.2.prev sv level⟩
    · simpa only [resident,head] using now.1
    rw [←head]
    exact now.2.1
  have high' : high j a x s :=
    priorPhase.prev large sv (congrArg (fun n => n-Gap15.stopAt j.s) level)
  have past := list.start.trans_lt ts
  have cost := paid s past sv sw before high' ⟨t,F,ts.le,list,room⟩
  exact (cost.at_read (j:=⟨x,v⟩) near.le (march_range _).1 level.symm rad.symm).trans
    (monotone past.le sv)

end
end Gacs.Paper.Frontier.Stage.FirstBlock
