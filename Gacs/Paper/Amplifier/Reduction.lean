module

public import Gacs.Paper.Amplifier.Copy
public import Gacs.Paper.Amplifier.Trickle

/-! Consumer E feeds B and C. Open physical
claims are grouped by their real suppliers.
F includes the two actual arms of 20.6.
G must deliver the local creation races and
clock price of an inherited color. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} {c : ℝ} (o : Orbit b) (m : Trial b c)

def LocalTransport := ∀ n w, w ∈ starts m → reliable o m n w →
  replenish (shown o) w n ∧ move (shown o) w n

/-- §21.8. A color that lasts on the upper level comes down one level. -/
def Present := ∀ n w, w ∈ starts m → reliable o m n w → reliable o m (n+1) w →
  ∀ s, lasts (shown o) w s (n+1) → descends (shown o) w s n

/-- Local creation and transport and the descent of a lasting
color at every adjacent pair suffice for both §21 color laws. -/
theorem both_laws (h : LocalTransport o m) (d : Present o m) :
    Preserves o m := by
  intro n w k g j s
  obtain ⟨p,z⟩ := h n w k g
  obtain ⟨p',z'⟩ := h (n+1) w k j
  exact ⟨lasting o w n g.1 p z s,d n w k g j s (lasting o w (n+1) j.1 p' z' s)⟩

structure Implements (o : Orbit b) (c : ℝ) : Prop where
  clean : ∀ r : Trial b c, StepClean o r
  random : ∀ r : Trial b c, Copies o r
  direct : ∀ r : Trial b c, LocalTransport o r
  represented : ∀ r : Trial b c, Present o r
  grow : ∀ r : Trial b c, Funded o r → Lift21.TransferCost r (shown o)

/-- For the unchanged homogeneous
target the simulation and terminal
inequalities reduce to one orbit of
finite rules with F's adjacent §20 checks,
predictable Randomize and arm traces,
G's local transport, and the one-hole
transfer estimate of C from D. -/
theorem target_of_implementation (h : ∀ d : ℝ, 1 < d →
    ∃ g : Bottom, Ready g.plan ∧ ∃ v : Orbit g, Implements v d) : SelfOrg.WideTarget := by
  apply target_of_local
  intro d k
  obtain ⟨g,l,v,s⟩ := h d k
  exact ⟨g,l,v,fun r => ⟨s.clean r,s.random r,both_laws v r (s.direct r) (s.represented r),
    s.grow r⟩⟩

end
end Gacs.Paper.SelfOrg
