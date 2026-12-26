module

public import Gacs.Paper.Time19.Header

/-! §19.7. Split the paid pulse at the retained register of pitch
zero. No conclusion about a future draw is read by the picker. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open WorkBand Stage Stage.Pending Gacs.Paper.Uniform
open scoped Classical ENNReal
noncomputable section

abbrev firstAge (s : Level) := Live.Caller.Ballots.starts s none
abbrev endAge (s : Level) := firstAge s + 2*s.Q

def Kept {g : Goal} (j : Stage (installed g) g.val) (o : ℤ) (lo hi : Time) (bit : Bool) :=
  ∀ t ∈ Set.Icc lo hi, firstAge j.s ≤ heightAt j o 0 t → heightAt j o 0 t < endAge j.s →
    (Caller.bank (Ribbon.receiver305 g).frame j.n (j.h (WorkBand.point j o 0) t)).retained = bit

def Switches : Prop :=
  ∀ g (j : Stage (installed g) g.val) (e : j.Task) hi, j.startBirth →
    e.clearWork → Period g e hi →
      ∃ i k t, Precursor (installed g) j.n e.x e.a e.u j.w i ∧
        Ten.dates12 j.L.L j.M.P j.h e.x (i+delay (installed g).plan j.n:ℕ) k t ∧
        j.L.L.present (j.h e.x t) ∧
        Kept j e.x (seedAt j.s e.u) hi (SelfOrg.bitAt (installed g).orbit j.n e.x j.w t)

def Relay : Prop :=
  ∀ g (j : Stage (installed g) g.val) (o : ℤ) lo hi pivot bit,
    Stretch j o lo hi pivot → Kept j o lo hi bit →
    Finish.toss (Ribbon.receiver305 g) j o lo hi = bit

def FromSwitches : Prop := Switches → Pulse
end
end Gacs.Paper.Frontier.Time19
