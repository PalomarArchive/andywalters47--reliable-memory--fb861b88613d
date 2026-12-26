module

public import Crest23.Bill

/-! The original §16.4 balances, charging a consulted blocker only
on the actual DelayLink through the held predecessor. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal Control
noncomputable section

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)
  {o x : ℤ} {a b t u v w : Time}
open Control (cells)
theorem block_move
    (st : Seven.nextSwitch j.h x w v) (lag : v ≤ w+j.s.high)
    (start : w ≤ u) (wait : u+j.s.low/4 ≤ v) (near : v ≤ u+j.s.high)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (now : j.priorCell o a ⟨x,v⟩)
    (old : j.priorCell o a ⟨x,w⟩)
    (price : splitBalance j.r j.h b ⟨x,w⟩ (j.calls x w))
    (free : (headAt j.r j.h ⟨x,w⟩).frozen.val = 0)
    (read : ∀ y, DelayLink j.r j.h ⟨y,u⟩ ⟨x,w⟩ 0 0 →
      DelayLink j.r j.h ⟨y,u⟩ ⟨x,v⟩ 0 0 → j.priorCell o a ⟨y,u⟩ → splitBalance j.r j.h b ⟨y,u⟩ 0)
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
  have past : DelayLink j.r j.h ⟨y,u⟩ ⟨x,w⟩ 0 0 := by
    unfold DelayLink at line ⊢
    rw [← ag,← rad]
    exact line
  have cur : DelayLink j.r j.h ⟨y,u⟩ ⟨x,v⟩ 0 0 := by
    unfold DelayLink at line ⊢
    rw [same,stay]
    exact line
  exact j.prior_link now wait near cur place (j.calm_link place valid.2.2.2 line) c (read _ past cur)

theorem block_cut
    (st : Seven.nextSwitch j.h x w v) (lag : v ≤ w+j.s.high)
    (start : w ≤ u) (wait : u+j.s.low/4 ≤ v) (near : v ≤ u+j.s.high)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (row : Nineteen.cohort j.r j.h o u) (safe : guard j.M j.h x u true)
    (now : j.priorCell o a ⟨x,v⟩)
    (old : j.priorCell o a ⟨x,w⟩)
    (price : splitBalance j.r j.h b ⟨x,w⟩ (j.calls x w))
    (free : (headAt j.r j.h ⟨x,w⟩).frozen.val = 0)
    (read : ∀ y, DelayLink j.r j.h ⟨y,u⟩ ⟨x,w⟩ 0 0 →
      DelayLink j.r j.h ⟨y,u⟩ ⟨x,v⟩ 0 0 → j.priorCell o a ⟨y,u⟩ → splitBalance j.r j.h b ⟨y,u⟩ 0)
    (begun : a ≤ w) (top : (headAt j.r j.h ⟨x,w⟩).age.val = j.s.U-1) :
    splitBalance j.r j.h b ⟨x,v⟩ (j.calls x v) := by
  have pos : 0 < j.s.low := (limits j.s).2.2.1
  have early : u < v := (lt_add_of_pos_right _ (by positivity : 0 < j.s.low/4)).trans_le wait
  have eq := throughout j.ground.regular.right st start early
  obtain ⟨head,count,ag,rad⟩ := j.data_eq eq 0
  have l := old.2.1.body top.not_lt
  have nz := (j.prior_age now (begun.trans st.1.le)).ne'
  have good := old.1
  rw [← head] at l free top
  simp only [resident,← head] at good
  have h := top
  have c := free
  obtain ⟨no,_,addr,time,clk⟩ := old_edge act l nz now.1.1 c h
  have same : age j.r j.h ⟨x,v⟩ 0 = age j.r j.h ⟨x,u⟩ 0 :=
    congrArg (fun t : Age j.s => t.val+0*j.s.U) time.symm
  have dist : radius j.r j.h ⟨x,v⟩ = radius j.r j.h ⟨x,u⟩ :=
    congrArg (fun a : Address j.s => (a.val-center j.s).natAbs) addr.symm
  have ed : j.calls x v = marchLeft (Control.marchClock (j.inputAt x u)) :=
    congrArg marchLeft clk.symm
  rcases terminal_count act h l c no now.1.1
      (fun out => j.cut_peer good l h out safe row) with less|⟨short,b,adj,mem,pair,stop⟩
  · exact price.count lag (same.trans ag) (dist.trans rad)
      (by rw [ed,← count,← head];exact less)
  have seen : ((j.inputAt x u).side b).2 = j.data (Ten.shift x b j.M.B) u := (nearby adj).2
  have data : (Control.cells (j.inputAt x u)).side b = headAt j.r j.h ⟨Ten.shift x b j.M.B,u⟩ :=
    congrArg (fun z => z.repair.toCell) seen
  rw [data] at pair stop mem
  have loc : Ten.shift x b j.M.B = x+sign b*j.s.B := by
    change Ten.shift x b j.s.B = _
    cases b <;> simp [Ten.shift,sign,sub_eq_add_neg]
  obtain ⟨other,block⟩ := cut_link (i:=⟨Ten.shift x b j.M.B,u⟩) (dir:=b) good h loc pair stop 0
  have past : DelayLink j.r j.h ⟨Ten.shift x b j.M.B,u⟩ ⟨x,w⟩ 0 0 := by
    unfold DelayLink at block ⊢
    rw [← ag,← rad]
    exact block
  have cur : DelayLink j.r j.h ⟨Ten.shift x b j.M.B,u⟩ ⟨x,v⟩ 0 0 := by
    unfold DelayLink at block ⊢
    rw [same,dist]
    exact block
  exact j.prior_link now wait near cur other (.inr mem) (ed.le.trans short) (read _ past cur)

end Stage
end
end Gacs.Paper.Frontier
