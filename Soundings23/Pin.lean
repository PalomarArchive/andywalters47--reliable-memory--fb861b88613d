module

public import Estuary23.PayGuard
public import Wait.Alike

/-! §20.3. Keep the original strike and test the actual instruction on a
protected pass. The two member observations have separate dates and sites. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4700
set_option maxHeartbeats 2900000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}

namespace Thrust
def TraceBit (j : MachineStage g) (o : ℤ) (z T D : Time) (P : Control.D j.s → Prop) : Prop :=
  ∃ r x, r ≤ T ∧ r ≤ D ∧ z+500*halfRead j.s ≤ r ∧
    T ≤ r+10000000000000000000000000000*halfRead j.s ∧
    belonging j.A o x r ∧ j.s.process+4*j.s.Q < (j.data x r).core.val.age.val ∧ P (j.data x r)
end Thrust

namespace Harbor
def chosen (k : j.Task) (init : j.startBirth) (b : Bool) : Duet.Any.Record (completed k).window
    (alternative (skip k GTargets.relight_bound init) b) :=
  ⟨(Shelter.read k GTargets.relight_bound init b).toFlight⟩
end Harbor

namespace Soundings

/-- All witnesses of a single OldStrike, including the actual late arm. -/
structure Row (j : MachineStage g) (e : j.New) where
  X : ℤ
  b : Time
  owner : LastOwner (g:=g) j e.x X b e.v
  short : e.v ≤ b+9000000*halfRead j.s
  P : Time
  W : Time
  k : ℕ
  d : Bool
  x : ℤ
  z : Time
  o : ℤ
  side : o = Ten.shift e.x (!d) j.s.next.B
  warm : 10*j.s.high ≤ P
  date : W = P+4200*halfRead j.s
  old : W+500050*halfRead j.s=b
  early : W < e.v
  bound : e.v ≤ P+reachSpan j.s
  on : k < j.s.Q
  quiet : Quiet j.s j.L j.h (Nineteen.place j.s e.x k) P e.v
  badge :
    let y := Nineteen.place j.s e.x k
    let l := atCell j.A ⟨y,W⟩
    Mature l (15000000*j.s.Q) ∧ Twelve.colony y l.toHead = e.x ∧
      l.kind = .growth d ∧ l.color = e.read.2.1.core.val.color
  reachAt : j.reach o x
  hit : j.h x z ∈ j.L.L.bad
  start : e.a < z+3*j.s.high
  recent : z ≤ W+3*j.s.high
  cost : e.v+9000000000000000000000*halfRead j.s < z+3*j.s.high+j.s.next.high
  T : Time
  y : ℤ
  window : T ≤ W
  offset : z+500*halfRead j.s ≤ T
  signal : armSignal j e d T y
  last : ∀ c, z+21*j.s.high ≤ c → c ≤ T → c+3*j.s.high ≤ e.v → ¬captures j.r j.h o c
  owners : ∀ X u, LastOwner (g:=g) j o X u T → u < z+2000018*j.s.high

def Prior (a : Row j e) : Prop :=
  ∃ Y b₀, LastOwner (g:=g) j a.o Y b₀ a.T ∧ b₀+13000000000*halfRead j.s ≤ a.z

/-- One protected launch. A recovered window starts at the capture.
A task uses the literal canonical launch of its own itinerary. -/
structure Slot (a : Row j e) (init : j.startBirth) where
  p : j.RecoveryWindow
  s : Six.Schedule p
  home : p.y = a.o
  cap : captures j.r j.h p.y p.u
  first : p.u ≤ a.z+21*j.s.high
  soon : a.z ≤ p.u+j.s.next.high+603*halfRead j.s
  span : p.v ≤ p.u+2*j.s.next.high
  r : Fin 3
  f : Duet.Any.Record p r
  fits : Duet.Any.fitsSix p s r f
  center : f.home = Nineteen.letter j.r.tracks (Nineteen.block j.s j.L j.h p.y p.u)
  source :
    (p.a=p.u ∧ Harbor.nearGuard j p.y p.a) ∨
    ∃ k : j.Task, k.u ≤ a.T ∧ k.v ≤ e.v ∧ p = (completed k).window ∧
      HEq s (itinerary k GTargets.relight_bound init) ∧
      HEq f (Harbor.chosen k init (decide (skip k GTargets.relight_bound init = 1)))

/-- Separate active observations test the same output. Permission belongs to
the actual direction, and the tone is the observed dominant at T. -/
def Mismatch (a : Row j e) {init : j.startBirth} (p : Slot a init) : Prop :=
  let out := (j.U.Tr p.f.vote.arg).1
  let badge := (j.data a.y a.T).core.val.color
  a.z+2000*halfRead j.s ≤ p.s.summit ∧
  Thrust.TraceBit j a.o a.z a.T p.s.summit (fun x => x.core.val.growing a.d = true) ∧
  Thrust.TraceBit j a.o a.z a.T p.s.summit (fun x => x.core.val.color = badge) ∧
  (out.approval a.d = false ∨ (out.approval a.d = true ∧ badge ≠ out.core.val.color))

def Exception (j : MachineStage g) (init : j.startBirth) (e : j.New) :=
  ∃ a : Row j e, ¬ Prior a ∨ (Prior a ∧ ∃ p : Slot a init,
    p.s.summit < a.z+2000*halfRead j.s ∨ Mismatch a p)

end Soundings

def SoundingRest : Prop :=
  ∀ g (j : MachineStage g) (init : j.startBirth), MailTime.seen g j →
    ∀ e : j.New, ¬LinkedLast j e → ¬RecentGerm j e → ShortOwner j e →
      Survey j e → ¬DryBirth j e → OldStrike j e → Soundings.Exception j init e →
      Newborn.originAt j e

def SoundingCase : Prop :=
  ∀ g (j : MachineStage g) (init : j.startBirth), MailTime.seen g j →
    Twenty.Clock j.r j.h j.c j.M → Harbor.installed j init →
    ∀ e : j.New, ¬LinkedLast j e → ¬RecentGerm j e → ShortOwner j e →
      Survey j e → ¬DryBirth j e → OldStrike j e →
      Newborn.originAt j e ∨ Soundings.Exception j init e

theorem restore_sounding (paid : SoundingCase)
    (clock : ∀ g (j : MachineStage g), j.startBirth → Twenty.Clock j.r j.h j.c j.M)
    (finish : ∀ g (j : MachineStage g) (init : j.startBirth), Harbor.installed j init)
    (rest : SoundingRest) : StrikeRest := by
  intro g j init seen e unlinked other short survey wet old
  rcases paid g j init seen (clock g j init) (finish g j init) e unlinked other short survey wet old with
    done|rem
  · exact done
  exact rest g j init seen e unlinked other short survey wet old rem

end
end Gacs.Paper.Frontier.Cradle.Glass
