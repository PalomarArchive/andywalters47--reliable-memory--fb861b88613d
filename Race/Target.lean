module

public import Race.Base
public import Finish.Island
public import Gacs.Paper.Frontier.Header24
public import Gacs.Paper.Frontier.Rim24
public import Sound23.Pin
public import Gacs.Paper.Lift21.ScoreTarget
public import Gacs.Paper.Frontier.BirthLifetime
public import Gacs.Paper.Frontier.HueCarry
public import Gacs.Paper.Frontier.BirthEcho
public import Gacs.Paper.Frontier.TimeRelay

/-! Theorem 3.1 on the line from the counted form of growth and the color
field. The present growth field implies the counted form. -/

@[expose] public section

namespace Gacs.Paper.Race
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty Frontier
open scoped Classical ENNReal
noncomputable section

/-- For every goal, trial, level and target there is a legal plan of
requests such that every clean history without an arrival has at most the
priced number of rounds free of a bad reading. -/
def GrowthCount : Prop :=
  ∀ g (m : Trial (Assembly.receiver.design g).base g.val) (n : ℕ) (x : ℤ),
    Lift21.Counted m (Assembly.receiver.design g).orbit n x

def OriginTrace : Prop :=
  ∀ g (r : Rise (Assembly.receiver.design g) g.val),
    (Cradle.Splice.lower r).startBirth →
    Stage.evaluated Assembly.receiver g (Cradle.Splice.lower r) →
    Cradle.Splice.RimOnly r

theorem base : Base := ⟨⟩

theorem seeded : Time19.Seeded := fun c j => base.firstBirth c j

variable (g : Goal) (m : Trial (Assembly.receiver.design g).base g.val)

theorem advance (n : ℕ) (x : ℤ) (w) (i : Lift21.LocalInput m (Assembly.receiver.design g).orbit n x w)
    (e : Lift21.arrived (Assembly.receiver.design g).orbit w n x) :
    Lift21.oneBody (Assembly.receiver.design g).orbit w n x := by
    let f := base
    let j : Stage (Assembly.receiver.design g) g.val := ⟨m,n,w,i.init,i.level⟩
    let r : Rise (Assembly.receiver.design g) g.val := ⟨m,n,x,w,i,e⟩
    have quick := (Ignition.printed (Cradle.Glass.residual.1 WorkBand.Cycle.Shelter.Duet.FirstInk.Impact.initialTape)).2 g j (f.firstBirth g j)
      (f.entryAndSeen g j).2 (f.played g j) i.next
    exact Reach.one r (f.firstBirth g (j.riseAfter i.next)) quick
      (f.localTransport g m (n+1) w i.init i.next).1

theorem origins (origin : OriginTrace) (g : Goal) (m : Trial (Assembly.receiver.design g).base g.val)
    (n : ℕ) (x : ℤ) (w) (i : Lift21.LocalInput m (Assembly.receiver.design g).orbit n x w)
    (e : Lift21.arrived (Assembly.receiver.design g).orbit w n x) :
    Lift21.Attributed m (Assembly.receiver.design g).orbit w n x := by
    let f := base
    let r : Rise (Assembly.receiver.design g) g.val := ⟨m,n,x,w,i,e⟩
    let j : Stage (Assembly.receiver.design g) g.val := ⟨m,n,w,i.init,i.level⟩
    have quick := (Ignition.printed (Cradle.Glass.residual.1 WorkBand.Cycle.Shelter.Duet.FirstInk.Impact.initialTape)).2 g j (f.firstBirth g j)
      (f.entryAndSeen g j).2 (f.played g j) i.next
    have big := Assembly.receiver.large g
    have hue := FirstHue.carry r big (f.firstBirth g (j.riseAfter i.next)) quick (Cradle.Splice.local_ink_of_noFirst
      g r (f.firstBirth g j) (f.played g j)
      ((Cradle.Splice.rim_iff_noFirst r (f.firstBirth g j) big).mp
        (origin g r (f.firstBirth g j) (f.played g j)))
      (Cradle.Splice.header_of_capture g r (f.played g j)))
    exact ⟨(OpeningCut.padded r).lo,(OpeningCut.padded r).hi,(OpeningCut.ready r).1,
      (OpeningCut.ready r).2,FirstHue.root r big hue⟩

theorem development (count : GrowthCount) (origin : OriginTrace) :
    Lift21.CountedDevelopment m (Assembly.receiver.design g).orbit :=
  ⟨count g m,advance g m,origins origin g m⟩

theorem wideTarget (count : GrowthCount) (origin : OriginTrace) : SelfOrg.WideTarget := by
  apply Lift21.countedTarget
  intro d h
  let a : Goal := ⟨d,h⟩
  exact ⟨(Assembly.receiver.design a).base,Assembly.receiver.margins a,
    (Assembly.receiver.design a).qread,Assembly.receiver.hardware a,Assembly.receiver.uniformAt a,
    fun t => ⟨base.physical a t,base.localTransport a t,development a t count origin⟩⟩

/-- Theorem 3.1 on the line from the two inputs, the first one weakened. -/
theorem target (count : GrowthCount) (origin : OriginTrace) : Gacs.Strong.Target := by
  intro c h
  obtain ⟨q,d,P,F,w⟩ := wideTarget count origin c h
  exact ⟨q,d,P,F,Gacs.Strong.wider_suffices w⟩

end
end Gacs.Paper.Race
#print axioms Gacs.Paper.Race.target
#print axioms Gacs.Paper.Race.seeded
