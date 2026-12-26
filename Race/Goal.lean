module

public import Race.Target
public import Race.BlockTarget

/-! Theorem 3.1 on the line from the block form of growth and the color field. -/

@[expose] public section

namespace Gacs.Paper.Race
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty Frontier
open scoped Classical ENNReal
noncomputable section

/-- The growth field in the form this proof uses: at every level and target there is a legal plan of
requests in blocks, cheap enough, and every clean history without an arrival spoils all its blocks. -/
def BlockGrowth : Prop :=
  ∀ g (m : Trial (Assembly.receiver.design g).base g.val) (n : ℕ) (x : ℤ),
    Lift21.Blocked m (Assembly.receiver.design g).orbit n x

theorem blockDevelopment (grow : BlockGrowth) (origin : OriginTrace) (g : Goal)
    (m : Trial (Assembly.receiver.design g).base g.val) :
    Lift21.BlockedDevelopment m (Assembly.receiver.design g).orbit where
  pursue := grow g m
  advance := advance g m
  origins := origins origin g m

theorem blockWideTarget (grow : BlockGrowth) (origin : OriginTrace) : SelfOrg.WideTarget := by
  apply Lift21.blockedTarget
  intro d h
  let a : Goal := ⟨d,h⟩
  exact ⟨(Assembly.receiver.design a).base,Assembly.receiver.margins a,
    (Assembly.receiver.design a).qread,Assembly.receiver.hardware a,Assembly.receiver.uniformAt a,
    fun t => ⟨base.physical a t,base.localTransport a t,blockDevelopment grow origin a t⟩⟩

theorem target' (grow : BlockGrowth) (origin : OriginTrace) : Gacs.Strong.Target := by
  intro c h
  obtain ⟨q,d,P,F,w⟩ := blockWideTarget grow origin c h
  exact ⟨q,d,P,F,Gacs.Strong.wider_suffices w⟩

end
end Gacs.Paper.Race
#print axioms Gacs.Paper.Race.target'
