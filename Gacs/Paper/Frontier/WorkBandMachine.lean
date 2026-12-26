module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.WorkBandAtCompute
public import Gacs.Paper.Frontier.WorkBandHue

/-! §19.5. From the actual narrow-bank data and local latch snapshots at entry to Compute, evaluate all three corrected letters and both adjacency pins. Exact agreement of these semantics with the instruction stream after Legalize is a separate obligation. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Cycle
open Caller.Field Loading Loading.Post
open Live.Parity.Height

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
    (b : Stretch j o lo hi pivot)

def siteTag (o : ℤ) (lo hi : Time) (d : Bool) (i : ℕ) :=
  ((memory j o i (moment a j o lo hi i (j.s.compute+1))).latch.port d).adj

def pinsAt (o : ℤ) (lo hi : Time) (d : Bool) :=
  let sample := siteTag a j o lo hi d
  Live.majority (sample (RelayVote.left j.s.Q)) (sample (RelayVote.mid j.s.Q))
    (sample (RelayVote.right j.s.Q))

/-- The three letters as they are stored, with the colors in the words. -/
def bareMachine (o : ℤ) (lo hi : Time) : Ten.Input j.U.S :=
  let x := rawAt a j o lo hi
  Ribbon.physical (a.headerWidth j.n) x (fun _ => x) (pinsAt a j o lo hi)

/-- The input of the program: the color address shows the physical color of the row. -/
def atMachine (o : ℤ) (lo hi : Time) : Ten.Input j.U.S := Upper.dress (rowHue j o lo) (bareMachine a j o lo hi)

theorem machineClean : j.proper (atMachine a j o lo hi) :=
  ⟨Upper.dress_clean _ (Ribbon.physical_clean (a.headerWidth j.n) _ _ _),Upper.tone_dress _ _,Upper.dress_matched _ _⟩

/-- Paint keeps the kind of a side. -/
theorem machineSide {o : ℤ} {lo hi : Time} {d : Bool} (on : j.U.L.present ((bareMachine a j o lo hi).side d)) :
    j.U.L.present ((atMachine a j o lo hi).side d) := by
  have same {t : Level} {k : ℕ} (c : Bool) (z : Ten.Input (Upper.Letter t k)) :
    ((Upper.dress c z).side d).2.1.kind = (z.side d).2.1.kind := rfl
  exact fun gone => on ((same _ _).symm.trans gone)

/-- Paint keeps the kind of the center. -/
theorem machineMid {o : ℤ} {lo hi : Time} :
    (atMachine a j o lo hi).center.2.1.kind = (bareMachine a j o lo hi).center.2.1.kind := by
  have same {t : Level} {k : ℕ} (c : Bool) (z : Ten.Input (Upper.Letter t k)) :
    (Upper.dress c z).center.2.1.kind = z.center.2.1.kind := rfl
  exact same _ _

include b

theorem bareHome (date : u ∈ Set.Icc lo hi) (cap : captures j.r j.h o u) :
    (bareMachine a j o lo hi).center = letter j.r.tracks (block j.s j.L j.h o u) :=
  captureAtCompute a j b date cap

theorem machineLetter (date : u ∈ Set.Icc lo hi) (cap : captures j.r j.h o u) :
    (atMachine a j o lo hi).center = Upper.dye (rowHue j o lo) (letter j.r.tracks (block j.s j.L j.h o u)) :=
  congrArg (Upper.dye (rowHue j o lo)) (bareHome a j b date cap)

theorem machineKind (date : u ∈ Set.Icc lo hi) (cap : captures j.r j.h o u) :
    (atMachine a j o lo hi).center.2.1.kind = (content j.r.tracks (block j.s j.L j.h o u)).2.1.kind :=
  (congrArg (fun z : j.U.S => z.2.1.kind) (machineLetter a j b date cap)).trans (content_kind a j).symm

/-- An occupied center is the word which the decoder shows. -/
theorem machineHome (date : u ∈ Set.Icc lo hi) (cap : captures j.r j.h o u)
    (old : (content j.r.tracks (block j.s j.L j.h o u)).2.1.kind ≠ .vac) :
    (atMachine a j o lo hi).center = content j.r.tracks (block j.s j.L j.h o u) := by
  rw [content_kind a j] at old
  rw [content_dye a j old,(b.passage 0).rowHue_eq (ink_on a j) date]
  exact machineLetter a j b date cap

theorem actualDoor (d : Bool) :
    atDoors j o lo hi d ((atMachine a j o lo hi).adjacent d) := by
  have tagReady (k : ℕ) (ok : k < j.s.Q) :
      atDoor j o lo hi k d (siteTag a j o lo hi d k) := by
    have arrive := Recheck.cross a j b ok (d:=j.s.compute+1) le_self_add (stages j.s).2.2.1
    exact ⟨_,arrive.date,arrive.atAge,rfl⟩
  obtain ⟨s₀,s₁,s₂⟩ := Adj.locations (s:=j.s)
  exact ⟨_,_,_,tagReady _ s₀,tagReady _ s₁,tagReady _ s₂,rfl⟩

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
