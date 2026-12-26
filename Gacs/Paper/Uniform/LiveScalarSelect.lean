module

public import Gacs.Paper.Uniform.LiveScalarSilent

/-! §19.11. The last actual vote uses all three already complete candidates. Both rails are selected from their own stored inputs at this call. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Scalar
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n k j r : ℕ} {y : Wave.Triple s}

open Pulse Pulse.BusRun

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (setup : p.setup = 305)
include h reads md setup
variable (cap : Slot.boxes ≤ mailCount s) (ok : Height.Scale s.plan r)
    (codec : p.codec = Syntax.program)
include cap ok codec

theorem chosen (g : Symbols s.next) (k : Bits s.next r) :
    let a := index s.next g.val k.val
    registers v d x (date s.next a (resume s p)) a
      (Slot.box Slot.hold (rail s.next g)) = response v d x y ok g k := by
  intro a
  let t := callAt s p a
  let b := rail s.next g
  let f (M : Thread) := Live.majority (M (Slot.box 5 b)) (M (Slot.box 6 b)) (M (Slot.box 7 b))
  have e := ballotDate reads.cost
  have q := (stages s.next).1
  have small : a < s.next.Q := inside (s:=s.next) ok g k
  have addr : Wave.inside s.next a := ⟨by omega,by omega⟩
  have first : entry s.next a ≤ t := by rw [entry_date];unfold t callAt date;omega
  have last : t < date s.next a s.next.growing := by unfold t callAt date;omega
  have top : t+1 = date s.next a (resume s p) := by unfold t callAt date;omega
  have date₀ : Wave.count s.next a t = ballots s p + (s.next.Q-1) := by
    unfold t callAt
    rw [last_count _ _ (by omega),resumed]
    omega
  have acts : Does (issuedAt v y a (Wave.count s.next a t)) b f := by
    rw [date₀,(Bands.counting reads.cost).row _ (by omega) _ addr]
    exact Scalar.choose (u:=bench p s) (targetOrder v y) b
  have after : Protection.endAt (visitAt p s a) ≤ Wave.count s.next a t := by
    rw [date₀]
    change ballots s p ≤ _
    omega
  have out := addressing h reads md addr first last after b acts
  rw [top] at out
  refine out.trans ?_
  let u := Proc.word v d x a t
  have a₀ : u (Slot.box 5 b) = response v d x y ok g k := bank h reads md setup cap ok codec 0 g k
  have a₁ : u (Slot.box 6 b) = response v d x y ok g k := bank h reads md setup cap ok codec 1 g k
  have a₂ : u (Slot.box 7 b) = response v d x y ok g k := bank h reads md setup cap ok codec 2 g k
  change Live.majority (u (Slot.box 5 b)) (u (Slot.box 6 b)) (u (Slot.box 7 b)) = _
  rw [a₀,a₁,a₂]
  cases response v d x y ok g k <;> rfl


end
end Gacs.Paper.Uniform.Live.Parity.Scalar

