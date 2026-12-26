module

public import Gacs.Paper.Gap15.ClockFinalLink
public import Gacs.Paper.Gap15.ClockCharge

/-! G · §16.4 → §20.2. No exceptional debit is needed while a member is waiting to end its period. Charge its own timer or the exact earlier refusal. The record has not yet wrapped. -/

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

def still (x : Cell s) (y : Cell s) :=
  x.kind = .member ∧ x.frozen.val = 0 ∧ x.age.val = s.U-1 ∧ y.age.val ≠ 0 ∧ (x.doomed = true → x.addr.val = center s)

theorem terminal_step {w : Time}
    (st : Seven.nextSwitch j.h x w v) (lag : v ≤ w+j.s.high)
    (early : w ≤ u) (prior : u < v) (date : v < u+j.s.high)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (old : still (headAt j.r j.h ⟨x,w⟩) (headAt j.r j.h ⟨x,v⟩))
    (now : resident j.r j.h o ⟨x,v⟩)
    (own : resident j.r j.h o ⟨x,w⟩ → j.bank a k d x w)
    (near : ∀ y, resident j.r j.h o ⟨y,u⟩ → calm (headAt j.r j.h ⟨y,u⟩) → Timed j.r j.h a ⟨y,u⟩ k d) :
    j.bank a k d x v := by
  have eq := throughout j.ground.regular.right st early prior
  obtain ⟨head,count,ag,rad⟩ := j.data_eq eq k
  rw [← head] at old
  obtain ⟨l,c,h,nz,eligible⟩ := old
  obtain ⟨no,kind,addr,time,wait⟩ := old_edge act l nz now.1 c h
  have good : resident j.r j.h o ⟨x,u⟩ := by
    refine ⟨by rw [l];trivial,fun e => now.2.1 (kind.symm.trans e),?_⟩
    change x = o + (Control.cells (j.inputAt x u)).center.addr.val * (j.s.B:ℤ)
    rw [addr];exact now.2.2
  have same : age j.r j.h ⟨x,v⟩ k = age j.r j.h ⟨x,u⟩ k :=
    congrArg (fun t : Age j.s => t.val+k*j.s.U) time.symm
  have dist : radius j.r j.h ⟨x,v⟩ = radius j.r j.h ⟨x,u⟩ :=
    congrArg (fun a : Address j.s => (a.val-center j.s).natAbs) addr.symm
  have ed : j.calls x v = marchLeft (Control.marchClock (j.inputAt x u)) :=
    congrArg marchLeft wait.symm
  rcases final_step (w:=j.inputAt x u) h l c no eligible with less|⟨short,b,adj,body,pair,stop⟩
  · have paid := own (by simpa only [resident,head] using good)
    exact Reserved.count paid rfl (same.trans ag) (dist.trans rad) st.1.le lag
      (by rw [ed,← count];exact less)
  have seen : ((j.inputAt x u).side b).2 = j.data (Ten.shift x b j.M.B) u := (nearby adj).2
  have read : (Control.cells (j.inputAt x u)).side b = headAt j.r j.h ⟨Ten.shift x b j.M.B,u⟩ :=
    congrArg (fun z => z.repair.toCell) seen
  rw [read] at pair stop body
  have loc : Ten.shift x b j.M.B = x+sign b*j.s.B := by
    change Ten.shift x b j.s.B = _
    cases b <;> simp [Ten.shift,sign,sub_eq_add_neg]
  obtain ⟨other,block⟩ := cut_link (i:=⟨Ten.shift x b j.M.B,u⟩) (dir:=b) good h loc pair stop k
  apply Timed.blocked (near _ other (.inr body)) _ prior.le date (ed.le.trans short)
  unfold DelayLink at block ⊢
  rw [same,dist]
  exact block

end Stage

end
end Gacs.Paper.Frontier
