module

public import Gacs.Paper.Frontier.DuetStrandStore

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
variable {b : Bool} {u v₀ w : Time} {r : ℕ}
open Ribbon RS
variable {l : Fin 3} {z : ℕ}
open Gap15 Seventeen.Locus
variable {h : Time}

variable {p₀ : ℕ}

open WorkBand.Cycle.Shelter.Duet
namespace Strand
open SelfOrg Control FirstHue Seventeen
private theorem twoAt (x : Ten.Input View) (d : Bool) (l m : Fin 3) (apart : l ≠ m)
    (same : ∀ h : Fin 3, h = l ∨ h = m → Ballot.readAt x h d = b) :
    Rain.counted x d = b := by
  have left := same l (Or.inl rfl)
  have right := same m (Or.inr rfl)
  let p := fun w => x.center.old.narrow (Slot.box (Slot.vote w) d)
  change p l.val = b at left
  change p m.val = b at right
  change Live.majority (p 0) (p 1) (p 2) = b
  fin_cases l <;> fin_cases m <;> first
  | contradiction
  | simp only at left right; rw [left,right]; cases b <;> simp [Live.majority]


def Prepared (j : Stage a.design δ) (o : ℤ) (w : Time) (b : Bool) (i : ℕ)
    (l : Fin 3) (u : Time) : Prop :=
  Line j o u w b l i ∧ ∃ v, Wing.Band j o u v b l ∧ Wing.Sync (a:=a) j o u v l ∧
    inkAt j o v = inkAt j o w

theorem kept (f : Scalar.Symbols j.s) (k : Scalar.Bits j.s a.degree)
    (ready : Prepared (a:=a) j o w b (Scalar.index j.s f.val k.val) l u)
    (here : q ∈ Set.Icc u w)
    (lo : Rain.verdict j.s ≤ tickAt j (pitch j o (Scalar.index j.s f.val k.val)) q)
    (hi : tickAt j (pitch j o (Scalar.index j.s f.val k.val)) q < finishAge j.s) :
    tapeAt (a:=a) j o (Scalar.index j.s f.val k.val) q (Slot.box (Slot.vote l.val) (Scalar.rail j.s f)) =
      Ribbon.symbols j.s a.scale (asleep j.s (inkAt j o w)) f k := by
  obtain ⟨line,v,band,sync,ink⟩ := ready
  have flow := storage (a:=a) band line (Scalar.inside a.scale f k) here lo hi
  rw [←ink]
  exact (Ballot.saved (s:=j.s) a.scale flow _).trans (Wing.rail a j l band sync f k)

/-- Start the tally argument at the later of the two pass starts.
Both saved votes must therefore be available on the same read. -/
theorem finish {m : Fin 3} (f : Scalar.Symbols j.s) (k : Scalar.Bits j.s a.degree)
    (apart : l ≠ m) (le : v₀ ≤ u)
    (one : Prepared (a:=a) j o w b (Scalar.index j.s f.val k.val) l u)
    (two : Prepared (a:=a) j o w b (Scalar.index j.s f.val k.val) m v₀) :
    tapeAt (a:=a) j o (Scalar.index j.s f.val k.val) w (Slot.box Slot.util (Scalar.rail j.s f)) =
      Ribbon.symbols j.s a.scale (asleep j.s (inkAt j o w)) f k := by
  let i := Scalar.index j.s f.val k.val
  let d := Scalar.rail j.s f
  have site : i < j.s.Q := Scalar.inside a.scale f k
  have line := one.1
  have after : Rain.turn j.s l < finishAge j.s := by
    have := (extent j.s l).2
    unfold finishAge;omega
  obtain ⟨turn,q,first,event,age⟩ := cut a j i line site (finishAge j.s) after le_rfl
  let t := face (a:=a) j o u w i (finishAge j.s)
  have high : tickAt j (pitch j o i) q < finishAge j.s := by omega
  have early : Rain.verdict j.s ≤ tickAt j (pitch j o i) q := by
    unfold Rain.verdict Rain.width
    unfold finishAge at age
    omega
  have mark := (line.live t ⟨turn.1.le,turn.2.1⟩).1
  have late : Rain.base j.s + 8000*j.s.Q ≤ posAge j (pitch j o i) t := by
    have gate : tickAt j (pitch j o i) t = finishAge j.s := turn.2.2.1
    unfold tickAt Rain.clock finishAge at gate
    omega
  have path : Span (a:=a) j (pitch j o i) t w := by
    refine ⟨turn.2.1,fun r e => ?_,fun r e => ?_,fun r e mem => ?_⟩
    · exact (line.live r ⟨turn.1.le.trans e.1,e.2⟩).1.live
    · exact line.clear r ⟨turn.1.le.trans e.1.le,e.2⟩
    exact ((line.live r ⟨turn.1.le.trans e.1,e.2⟩).1.former mem).elim
  refine (relay a j path mark.former late d).trans ?_
  obtain ⟨_,old,out⟩ := tally a j i line site q _ first.le turn.2.1 event early high
  change tapeAt (a:=a) j o i (face (a:=a) j o u w i (finishAge j.s))
    (Slot.box Slot.util d) = _
  rw [out,Rain.vote]
  apply twoAt _ _ _ _ apart
  intro c use
  rw [Ballot.readAt,old]
  rcases use with rfl|rfl
  · exact kept f k one ⟨first.le,event.before.le.trans turn.2.1⟩ early high
  exact kept f k two ⟨le.trans first.le,event.before.le.trans turn.2.1⟩ early high

end Strand
end
end Gacs.Paper.Frontier.Cradle.Glass

