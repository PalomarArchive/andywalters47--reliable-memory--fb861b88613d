module

public import Gacs.Paper.Gap15.ClockPriorCut

/-! G · §16.4 → §20.2. The quarter-dwell lookback makes the old phase closed under each non-birth predecessor, including a member whose call sees a neighbor past the cut. -/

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


theorem old_read (st : Seven.nextSwitch j.h x w v)
    (start : w ≤ u) (wait : u+j.s.low/4 ≤ v)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (now : j.priorCell o a ⟨x,v⟩)
    (old : resident j.r j.h o ⟨x,w⟩)
    (kind : calm (headAt j.r j.h ⟨x,w⟩))
    (free : (headAt j.r j.h ⟨x,w⟩).frozen.val = 0) :
    j.priorCell o a ⟨x,w⟩ := by
  have pos : 0 < j.s.low := (limits j.s).2.2.1
  have early : u < v := (lt_add_of_pos_right _ (by positivity : 0 < j.s.low/4)).trans_le wait
  have eq := throughout j.ground.regular.right st start early
  have head := (j.data_eq eq 0).1
  refine ⟨old,kind,now.2.2.move ((add_le_add_left start _).trans wait) ?_⟩
  simp only [age,zero_mul,add_zero]
  have high : (headAt j.r j.h ⟨x,v⟩).age.val < j.s.U := Fin.isLt _
  by_cases top : (headAt j.r j.h ⟨x,w⟩).age.val < j.s.U-1
  case neg => omega
  have live := old.1
  rw [← head] at live free top ⊢
  let i := j.inputAt x u
  obtain ⟨_,_,move,_⟩ := open_motion act live now.1.1 free top
  change (j.data x v).repair.age.val ≤ (Control.cells i).center.age.val+1
  rw [← move]
  rcases march_cases (Control.cells i) i.center.2.marchWait free top with
    ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> rw [h] <;> omega

end Stage

end
end Gacs.Paper.Frontier
