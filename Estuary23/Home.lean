module

public import Gacs.Paper.Frontier.WorkBandMachine
public import Gacs.Paper.Frontier.HueKept
public import Estuary23.RangeJobs

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
open Systematic
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

open Caller.Field
namespace Post

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable (b : Hearing j o lo hi pivot) (on : i < j.s.Q)

variable {v : Time}
include b on
theorem retainedPartial (early : v ∈ Set.Icc lo hi) (under : heightAt j o i v < j.s.compute)
    (d : Bool) :
    (memory j o i lo).narrow (Slot.box Slot.util d) =
      (memory j o i v).narrow (Slot.box Slot.util d) := by
  let x := point j o i
  have life := b.run on
  have run : MemberRun j.A x lo v := ⟨j.ground,early.1,
    fun _ l => life.live _ ⟨l.1,l.2.trans early.2⟩,fun _ l => life.tests _ ⟨l.1,l.2.trans early.2⟩⟩
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x early.1
  have each (k : ℕ) (bound : k ≤ g.n) :
      (memory j o i (g.date k)).narrow (Slot.box Slot.util d) =
      (memory j o i lo).narrow (Slot.box Slot.util d) := by
    induction k with
    | zero => rw [g.first]
    | succ k ih =>
      have prev := Nat.le_of_succ_le bound
      apply Eq.trans _ (ih prev)
      by_cases stay : j.h x (g.date (k+1)) = j.h x (g.date k)
      · exact congrArg (fun z => (Caller.bank a.frame j.n z).narrow (Slot.box Slot.util d)) stay
      obtain ⟨u,act,eq⟩ := PairGrid.active (A:=j.A) g run bound stay
      have l := (g.point prev).1
      have r := (g.point prev).2.1
      have low : heightAt j o i (g.date k) < j.s.compute := by
        by_contra! high
        have h := b.heated on l (r.trans early.2) high
        exact under.not_ge (high.trans (b.strip.monotone on h.le r early.2))
      exact center a j b on ⟨l,g.strict _ _ (Nat.lt_succ_self _) bound,
        (g.point bound).2.1.trans early.2,act,eq,
        lt_of_eq_of_lt (congrArg (fun z => (j.A.F z).age.val) eq) low⟩ d
  have h := each _ le_rfl
  rw [g.last] at h
  exact h.symm

end Post
end
end Gacs.Paper.Frontier.WorkBand.Loading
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
    (b : Hearing j o lo hi pivot)

include b

theorem keptDigit (date : u ∈ Set.Icc lo hi) (cap : captures j.r j.h o u)
    (i : ℕ) (d : Bool) :
    scanAt a j o lo i (Slot.box Slot.util d) = scanAt a j o u i (Slot.box Slot.util d) := by
  by_cases on : i < (a.frame.lev j.n).Q
  · exact (Caller.link a.frame j.n (block j.s j.L j.h o lo) i on _).trans
      ((Post.retainedPartial a j b on date (Caller.young a j cap on) d).trans
        (Caller.link a.frame j.n (block j.s j.L j.h o u) i on _).symm)
  simp only [scanAt,Ribbon.bands,Ribbon.sites,dite_eq_right on]

theorem keptCode (date : u ∈ Set.Icc lo hi) (cap : captures j.r j.h o u) :
    Ribbon.wordAt (checks j.s) (degree j.s a.degree) Slot.util (scanAt a j o lo) =
      Ribbon.wordAt (checks j.s) (degree j.s a.degree) Slot.util (scanAt a j o u) := by
  funext g k
  unfold Ribbon.wordAt
  split
  · exact keptDigit a j b date cap _ false
  · exact keptDigit a j b date cap _ true

variable (obs : Serving.Dates j o lo hi (moment a j o lo hi))
include obs
theorem oldPartial (i : ℕ) (d : Bool) :
    rawAt a j o lo hi i (Slot.box Slot.util d) =
      scanAt a j o lo i (Slot.box Slot.util d) := by
  by_cases on : i < j.s.Q
  · rw [rawAt,ite_eq_left on]
    have edge := obs.cut i on j.s.compute le_rfl le_self_add
    obtain ⟨q,early,call,old⟩ := edge.2.2
    have under : heightAt j o i q < j.s.compute := Nat.lt_of_succ_le old.le
    have date : q ∈ Set.Icc lo hi := ⟨early.le,call.before.le.trans edge.1.2⟩
    have post : Post.Read j o lo hi i q q (moment a j o lo hi i j.s.compute) :=
      ⟨early.le,call.before,edge.1.2,call,rfl,under⟩
    exact (Post.center a j b on post d).trans
      ((Post.retainedPartial a j b on date under d).symm.trans
        (Caller.link a.frame j.n (block j.s j.L j.h o lo) i on _).symm)
  rw [rawAt,ite_eq_right on]

theorem partialCode (date : u ∈ Set.Icc lo hi) (cap : captures j.r j.h o u) :
    Ribbon.wordAt (checks j.s) (degree j.s a.degree) Slot.util (rawAt a j o lo hi) =
      Ribbon.wordAt (checks j.s) (degree j.s a.degree) Slot.util (scanAt a j o u) := by
  refine Eq.trans ?_ (keptCode a j b date cap)
  funext g k
  unfold Ribbon.wordAt
  split
  · exact oldPartial a j b obs _ false
  · exact oldPartial a j b obs _ true

theorem partialHome (date : u ∈ Set.Icc lo hi) (cap : captures j.r j.h o u) :
    Ribbon.readBand (a.headerWidth j.n) Slot.util (rawAt a j o lo hi) =
      letter j.r.tracks (block j.s j.L j.h o u) :=
  (Ribbon.shifted (a.headerWidth j.n) (partialCode a j b obs date cap)).trans
    (Ribbon.installedReads (p:=a.frame) (n:=j.n) a.scale (a.headerWidth j.n)
      (block j.s j.L j.h o u))

omit obs in
theorem partialHue (date : u ∈ Set.Icc lo hi) : rowHue j o u = rowHue j o lo :=
  run_hue ((b.run (ink_on a j)).during le_rfl date.1 date.2)

/-- The occupied center of the machine is the word shown at the capture. -/
theorem partialCenter (date : u ∈ Set.Icc lo hi) (cap : captures j.r j.h o u)
    (old : (atMachine a j o lo hi).center.2.1.kind ≠ .vac) :
    (atMachine a j o lo hi).center = content j.r.tracks (block j.s j.L j.h o u) := by
  have body : (bareMachine a j o lo hi).center = letter j.r.tracks (block j.s j.L j.h o u) := partialHome a j b obs date cap
  have live : (letter j.r.tracks (block j.s j.L j.h o u)).2.1.kind ≠ .vac := fun gone =>
    old ((machineMid a j).trans ((congrArg (fun z : j.U.S => z.2.1.kind) body).trans gone))
  have step : (atMachine a j o lo hi).center =
      Upper.dye (rowHue j o lo) (letter j.r.tracks (block j.s j.L j.h o u)) := congrArg (Upper.dye (rowHue j o lo)) body
  have hue : Upper.dye (rowHue j o lo) (letter j.r.tracks (block j.s j.L j.h o u)) =
      Upper.dye (rowHue j o u) (letter j.r.tracks (block j.s j.L j.h o u)) :=
    congrArg (fun c => Upper.dye c (letter j.r.tracks (block j.s j.L j.h o u))) (partialHue a j b date).symm
  exact (step.trans hue).trans (content_dye a j live).symm

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
