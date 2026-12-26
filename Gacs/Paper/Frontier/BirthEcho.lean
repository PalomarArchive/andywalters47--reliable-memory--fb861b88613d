module

public import Gacs.Paper.Frontier.BirthEchoGoal
public import Gacs.Paper.Frontier.BirthSeal

/-! 20.3. Readback chooses an actual issuing arm when it can. Both
this case and the test input compute the very same printed word. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Newborn
open Eleven Twelve Thirteen Fourteen Nineteen Gacs.Paper.Uniform
open Template Live Live.Access Live.Desk
open scoped Classical
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 1500000
variable {p : Design} {d : ℝ} (j : Stage p d) (e : j.Born)

private theorem source :
    (sender j e).2.2.1.kind.live ∧
    ((sender j e).2.2.1.req (!(sender j e).1)).on = true ∧
    (sender j e).2.2.1.core.val.color =
       (decoded j.r j.h e.x e.v).2.1.core.val.color := by
  unfold sender
  split
  next w =>
    obtain ⟨ok,act,on,color,_⟩ := picked j e w
    refine ⟨⟨?_,act⟩,on,color⟩
    intro empty
    have eq : Upper.dye false (pick j e w).2 = j.U.L.vacancy.vac :=
      by_contradiction fun q => ok ⟨empty,q⟩
    have seen : ((Upper.dye false (pick j e w).2).2.1.req (!(pick j e w).1)).on = true := on
    rw [eq] at seen
    cases h : (pick j e w).1 <;> rw [h] at seen <;> exact Bool.false_ne_true seen
  exact ⟨⟨Kind.noConfusion,Kind.noConfusion⟩,rfl,rfl⟩

theorem request :
    Single ⟨j.s,p.slots j.n,input j e⟩ (sender j e).1
      (decoded j.r j.h e.x e.v).2.1.core.val.color := by
  obtain ⟨live,k,z⟩ := source j e
  refine ⟨clean j e,rfl,?_,?_⟩
  · change (input j e).side _ = _
    simp only [input,Bool.not_eq_self,ite_false]
  have eq : (input j e).side (sender j e).1 = (sender j e).2 := by
    simp only [input,ite_true]
  dsimp only
  rw [eq]
  exact ⟨live,k,z⟩

theorem echo : EchoGoal := by
  intro p d j e q m v rules actual o
  have h := sealedBirth v _ _ _ (request j e)
  have observed : decoded j.r j.h e.x e.v = j.r.tracks.paint (j.r.tracks.hue (Nineteen.block j.s j.L j.h e.x e.v)) (j.r.tracks.pack o.control o.pkts) :=
    (readback j e).observed
  rw [← observed]
  change (decoded j.r j.h e.x e.v).2 =
    Upper.tr j.s (p.slots j.n) p.program.rules (p.args j.n) (Upper.tone (input j e))
  rw [Upper.tone_vac (show (input j e).center.2.1.kind = .vac from rfl),rules]
  exact actual.trans h.symm

end
end Gacs.Paper.Frontier.Newborn

