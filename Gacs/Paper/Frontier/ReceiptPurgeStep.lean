module

public import Gacs.Paper.Frontier.ReceiptPurgeCause
public import Gacs.Paper.Frontier.ReceiptBroke

/-! §18.1. Local preservation of a labelled value. A later physical scan at the same position cannot reuse a date preceding the switch just certified. Empty intervals require no value. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ) {x y : ℤ} {w u v t lo hi : Time} {k l : Bool} {f : Live.Field}

open Live.Mail Live.Mail.Drain
namespace ClearLine
variable {fromRow intoRow : ℕ → ℤ} {i : ℤ} {n : ℕ}

local notation "Cells" => physical j.s fromRow intoRow
local notation "J" => journal a j fromRow intoRow k f
local notation "X" => sight a j


variable {p : Token} {base : Time}

def Covered (fromRow intoRow : ℕ → ℤ) (k : Bool) (f : Live.Field) (n : ℕ)
    (property : ℤ → j.L.S → Token → Prop) (i : ℤ) (t : Time) :=
  ∀ p : Token, p.home = (n:ℤ) →
    journal a j fromRow intoRow k f t i = some p →
    property i (j.h (physical j.s fromRow intoRow i) t) p

def Drives (fromRow intoRow : ℕ → ℤ) (k : Bool) (f : Live.Field)
    (lo hi : Time) (n : ℕ) (base : Time)
    (property : ℤ → j.L.S → Token → Prop) :=
  ∀ i, (n:ℤ) ≤ i → within j.s i → ∀ u t, lo ≤ u → base ≤ u → t ≤ hi →
    PhysicalRead j.A (physical j.s fromRow intoRow i) u t →
      ∀ p : Token, p.home = (n:ℤ) → journal a j fromRow intoRow k f t i = some p →
      (journal a j fromRow intoRow k f u i = some p →
        property i (j.h (physical j.s fromRow intoRow i) u) p) →
      ((n:ℤ) < i → Covered a j fromRow intoRow k f n property (i-1) u) →
      property i (j.h (physical j.s fromRow intoRow i) t) p

variable {property : ℤ → j.L.S → Token → Prop}
    (route : Route a j fromRow intoRow k f lo hi)
    (guarded : Drives a j fromRow intoRow k f lo hi n base property)
include route guarded

local notation "Sound" => Covered a j fromRow intoRow k f n property
theorem afterward (on : within j.s i) (possible : (n:ℤ) ≤ i)
    (changed : switch j.h (Cells i) w)
    (whenAt : lo ≤ w) (recent : base ≤ w) (commit : Sound i w)
    (next : ∀ t ∈ Set.Icc w hi, (n:ℤ) < i → Sound (i-1) t) :
    ∀ t ∈ Set.Icc w hi, Sound i t := by
  intro t current
  let safe := fun x : j.L.S => ∀ p : Token, p.home = (n:ℤ) →
    probe a j k f i x = some p → property i x p
  by_contra invalid
  obtain ⟨v,after,byEnd,sw,miss,before⟩ := firstExit
    (x:=Cells i) (P:=safe) j.ground.regular.right j.ground.regular.finite current.1
      commit invalid
  have stop := byEnd.trans current.2
  obtain ⟨u,action⟩ := (positions a j route on).read_switch (whenAt.trans_lt after) stop sw
  have ordered : w ≤ u := le_of_not_gt fun h => action.stable _ h after changed
  apply miss
  intro p home seen
  exact guarded i possible on u v (whenAt.trans ordered) (recent.trans ordered)
    stop action p home seen (before _ ordered action.before _ home)
    (next u ⟨ordered,action.before.le.trans stop⟩)

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

