module

public import Harbor23.Pin
public import Bind22.Result
public import Gacs.Paper.S20.Before

/-! §20.3. A remaining sender with a known strike and an old authorization. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15 Seventeen.Locus
open Stage WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}

open WorkBand

namespace Harbor
/-- Conditional on the same Finish assumption used by the main transition
proof. No premise for the clear case. -/
def installed (j : MachineStage g) (init : j.startBirth) :=
  ∀ k : j.Task, k.Struck →
    Twenty.finish j.r j.h k.x k.a k.v (Shelter.projected g k
      (Shelter.select k GTargets.relight_bound init (Shelter.canonical k GTargets.relight_bound init)))
end Harbor

def armSignal (j : MachineStage g) (e : j.New) (d : Bool) (T : Time) (x : ℤ) :=
   let o := Ten.shift e.x (!d) j.s.next.B
   T < e.v ∧ e.v ≤ T+10000000000000*halfRead j.s ∧
   belonging j.A o x T ∧ j.s.process+4*j.s.Q < (j.data x T).core.val.age.val ∧
   (j.data x T).core.val.growing d = true ∧
   (j.data x T).core.val.color = e.read.2.1.core.val.color

def settled (j : MachineStage g) (e : j.New) (d : Bool) :=
   (∃ z, Newborn.ArmAt j e (!d,z)) ∧ standing j.r j.h (Ten.shift e.x (!d) j.s.next.B) e.v

def notYet (j : MachineStage g) (e : j.New) (b : Time) :=
  ∃ (P W : Time) (k : ℕ) (d : Bool) (x : ℤ) (z : Time),
    let y := Nineteen.place j.s e.x k
    let o := Ten.shift e.x (!d) j.s.next.B
    let l := atCell j.A ⟨y,W⟩
    10*j.s.high ≤ P ∧ W = P+4200*halfRead j.s ∧ W+500050*halfRead j.s=b ∧
    W < e.v ∧ e.v ≤ P+reachSpan j.s ∧ k < j.s.Q ∧ Quiet j.s j.L j.h y P e.v ∧
    Mature l (15000000*j.s.Q) ∧ Twelve.colony y l.toHead = e.x ∧
    l.kind = .growth d ∧ l.color = e.read.2.1.core.val.color ∧
    j.reach o x ∧ j.h x z ∈ j.L.L.bad ∧ e.a < z+3*j.s.high ∧ z ≤ W+3*j.s.high ∧
    e.v+9000000000000000000000*halfRead j.s < z+3*j.s.high+j.s.next.high ∧
    (∃ T q, T ≤ W ∧ z+500*halfRead j.s ≤ T ∧
        armSignal j e d T q ∧
        (∀ c, z+21*j.s.high ≤ c → c ≤ T → c+3*j.s.high ≤ e.v → ¬captures j.r j.h o c) ∧
        ∀ X u, LastOwner (g:=g) j o X u T → u < z+2000018*j.s.high)

/-- Keep the exact owner and its date. A settled bid already pays sourceAt. -/
def OldStrike (j : MachineStage g) (e : j.New) :=
  ∃ x b, LastOwner (g:=g) j e.x x b e.v ∧ e.v ≤ b+9000000*halfRead j.s ∧ notYet j e b

def StrikeRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬LinkedLast j e → ¬RecentGerm j e → ShortOwner j e →
      Survey j e → ¬DryBirth j e → OldStrike j e → Newborn.originAt j e

def StrikeCase : Prop :=
  ∀ g (j : MachineStage g) (init : j.startBirth), MailTime.seen g j →
    Twenty.Clock j.r j.h j.c j.M → Harbor.installed j init →
    ∀ e : j.New, ¬LinkedLast j e → ¬RecentGerm j e → ShortOwner j e →
      Survey j e → ¬DryBirth j e → Newborn.originAt j e ∨ OldStrike j e

theorem restore_strike (paid : StrikeCase)
    (clock : ∀ g (j : MachineStage g), j.startBirth → Twenty.Clock j.r j.h j.c j.M)
    (finish : ∀ g (j : MachineStage g) (init : j.startBirth), Harbor.installed j init)
    (rest : StrikeRest) : WetRest := by
  intro g j init seen e unlinked other short survey wet
  rcases paid g j init seen (clock g j init) (finish g j init) e unlinked other short survey wet with
    done|old
  · exact done
  exact rest g j init seen e unlinked other short survey wet old

end
end Gacs.Paper.Frontier.Cradle.Glass
