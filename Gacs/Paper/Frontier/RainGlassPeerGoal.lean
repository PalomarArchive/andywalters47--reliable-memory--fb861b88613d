module

public import Harbor23.StudioTone
public import Gacs.Paper.Frontier.RainGlassClip
public import Gacs.Paper.Frontier.CradleMoment

/-! §19.13. Three observable facts on actual printing pitches. No neighbor is presumed to have updated at the same age. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}

open Splice

abbrev eye (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    (j : Stage a.design δ) (o : ℤ) (i : ℕ) (q : Time) :=
  portsAt a.frame j.n (readAt a j (pitch j o i) q)

abbrev tapeAt (j : Stage a.design δ) (o : ℤ) (i : ℕ) (q : Time) :=
  (Caller.bank a.frame j.n (j.h (pitch j o i) q)).narrow

abbrev tickAt {ds : Design} (j : Stage ds δ) (x : ℤ) (q : Time) :=
  Rain.clock j.s (Splice.posAge j x q)

def PeerGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {i : ℕ} {u v q : Time},
    Studio j o u v b → i < j.s.Q → q ∈ Set.Icc u v →
    ∀ d : Bool, let h := if d then i+1 else i-1
    (d = false → 0 < i) → h < j.s.Q →
    ((eye a j o i q).side d).head.live = true ∧
      ((eye a j o i q).side d).old.narrow = tapeAt (a:=a) j o h q

def HeaderGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {i : ℕ} {u v q t : Time},
    Studio j o u v b → i < j.s.Q → u ≤ q → t ≤ v →
    PhysicalRead j.A (pitch j o i) q t →
    tickAt j (pitch j o i) q < Rain.base j.s + 1600*j.s.Q →
    let x := eye a j o i q
    x.center.head.member = false ∧ x.center.head.live = true ∧
    HomeBand.position j.s x.center.head.addr = i ∧ Rain.clock j.s x.center.head.age = tickAt j (pitch j o i) q ∧
    x.center.old.narrow = tapeAt (a:=a) j o i q ∧ x.center.color = Stage.Launch.tone (atCell j.A ⟨pitch j o i,v⟩) ∧
    ∃ (aux : ℕ) (adv : Bool), tapeAt (a:=a) j o i t =
      (issueWith Emergence.program j.s ⟨.guarded,305,aux⟩ x false adv).mail.narrow

end
end Gacs.Paper.Frontier.Cradle.Glass

