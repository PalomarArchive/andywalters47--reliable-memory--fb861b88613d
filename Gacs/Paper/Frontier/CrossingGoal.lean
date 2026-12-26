module

public import Gacs.Paper.Frontier.WorkBandVoice
public import Gacs.Paper.Frontier.CallerClipRail

/-! #4615. §§19.7,19.11–12. The two low order digits, the real saved
decision and both physical rails at a common, pre-combination reading.
The order is recorded for incoming vacancy (including a live result) and for
incoming and outgoing occupancy. Hold is combined in the second case only. There is no dry-codec assumption. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Crossing
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)

def tag (wipe : Bool) (w : ℕ) : Prop := if wipe then w%4 = 1 else 2 ≤ w%4

def first (s : Level) := Protection.begin ⟨s,0,305⟩ + 3*(⟨s,0,305⟩ : Visit).passCost
def tallyAt (s : Level) := Protection.endAt ⟨s,0,305⟩ - 2*s.Q

def available (o : ℤ) (t : Time) :=
  ∀ i < j.s.Q, first j.s ≤ heightAt j o i t ∧ heightAt j o i t ≤ tallyAt j.s

def memory (o : ℤ) (i : ℕ) (t : Time) :=
  Caller.bank a.frame j.n (j.h (point j o i) t)

def expected (wipe : Bool) (x : Memory) (bit : Bool) :=
  if wipe then false else
    x.narrow (Slot.box markedSlot bit) ^^
      Live.elect (fun r => x.narrow (Slot.box (Slot.vote r.val) bit))

def output (o : ℤ) (b snap : Time) (wipe : Bool) :=
  ∀ i < j.s.Q, ∀ bit,
    (memory a j o i b).narrow (Slot.box Slot.hold bit) =
      expected wipe (memory a j o i snap) bit

def carried (o : ℤ) (cap snap : Time) (wipe : Bool) :=
  ∀ i < j.s.Q, ∀ bit,
    (memory a j o i cap).narrow (Slot.box Slot.util bit) =
      expected wipe (memory a j o i snap) bit

def received (o : ℤ) (u b : Time) (wipe : Bool) :=
  ∀ i < j.s.Q, ∀ t ∈ Set.Icc u b,
    (heightAt j o i t + 1 = j.s.process →
      tag wipe (Live.RoundCast.choose (memory a j o i t).votes)) ∧
    (j.s.process ≤ heightAt j o i t → tag wipe (memory a j o i t).votes.order)

def Target : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {u b : Time} {pivot : ℕ}
    {z : Ten.Input j.U.S},
    Stretch j o u b pivot → Two j o u b z →
    (z.center.2.1.kind = .vac ∨ (issued a j z).kind ≠ .vac) →
    let wipe := decide (z.center.2.1.kind = .vac)
    received a j o u b wipe ∧
    (∃ snap ∈ Set.Icc u b, available a j o snap) ∧
    (z.center.2.1.kind ≠ .vac → ∀ snap ∈ Set.Icc u b, available a j o snap →
      output a j o b snap false ∧
      ∀ cap, Caller.Clip j o u b cap pivot → Nineteen.captures j.r j.h o cap →
        carried a j o cap snap false)

end
end Gacs.Paper.Frontier.WorkBand.Crossing

