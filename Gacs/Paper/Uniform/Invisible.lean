module

public import Gacs.Paper.Uniform.BootPrefix

/-! I → Upper.invisible. Even with arbitrary old data on the
hidden sides, the entire output word is the same before or after
the operational §10 masking. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Frontier
open scoped Classical Control
noncomputable section

theorem Rows.out_blur (w : Rows) (x : Sample) (a : w.data x.blur = w.data x)
    (b : w.aux x.blur = w.aux x) (c : w.order x.blur = w.order x) :
    w.out x.blur = w.out x := by
  funext i
  exact ((w.bits x.blur i).trans (by rw [a,b,c]; rfl)).trans (w.bits x i).symm

namespace Writer
variable (v : Writer) (r : Calls)

def rules : Rules := Boot.rules (v.rows r)

theorem legal (s : Level) (a : Upper.Sizes) :
    wellFormed (v.rules r) (settings s a) (Upper.total s a) := by
  let z := Upper.vacancy s.next (Upper.aux s a)
  exact Boot.legal ⟨s,a,⟨z,fun _ => z,fun _ => false⟩⟩ (v.rows r)

theorem same (x : Sample) : v.updated x.blur = v.updated x := by
  rw [updated,updated,next_blur,blur_twice]; rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem data_eq (x : Sample) : (v.rows r).data x =
    numberOf (Binary.record x.s) (v.updated x) := Eq.refl ((v.rows r).data x)

private theorem equal_data (x : Sample) :
    (v.rows r).data x.blur = (v.rows r).data x := by
  rw [v.data_eq r x.blur,v.data_eq r x,v.same x]
  rfl

theorem invisible (s : Level) (a : Upper.Sizes) :
    Upper.invisible s a (v.rules r) (settings s a) := by
  intro i _
  let x : Sample := ⟨s,a,i⟩
  apply Boot.blurred (v.rows r) x
  apply (v.rows r).out_blur x
  · exact v.equal_data r x
  · change v.utility x.blur = v.utility x
    rw [utility,utility,resetAt,resetAt,next_blur,blur_twice]; rfl
  · change v.tags x.blur = v.tags x
    rw [tags,tags,resetAt,resetAt,next_blur,blur_twice]; rfl

end Writer
end
end Gacs.Paper.Uniform.Template
