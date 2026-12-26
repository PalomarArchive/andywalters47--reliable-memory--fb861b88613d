module

public import Gacs.Paper.Frontier.RecoverTally

/-! §19.5. Two Legalize rounds. Each round uses two physical encoding traces, each fed the normalized digits with padding. The retained bits are identified at the vote, which then fixes the exact installed letter for both re-reads. No initialization of other storage is needed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Ribbon
open Gacs.Strong (Word)
open Twelve RS
noncomputable section
open scoped Classical
set_option synthInstance.maxSize 1024

open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
set_option maxRecDepth 2400
variable {s : Level} {r l : ℕ} (ok : Scale s.plan r) (room : Room s r)

def Volley (room : Room s r) (l : ℕ) (input output : Ink) :=
  let m : Visit := ⟨s,0,305⟩
  ∃ (time : ℕ) (voters : Ink) (reserve : Fin 3),
  3*(m.gap+2*m.code) ≤ time ∧ time < m.legalPeriod ∧
  output = applyAt (m.legalize l time) voters ∧
  ∀ a : Fin 3, a ≠ reserve → ∃ (x : Parity.Trace) (t : ℕ),
    (∀ i < checks s * (54*s.P), x t i Header.prepared =
      Upper.readBit (normalized room l input) i) ∧
    (Header.atLevel s (Slot.check a.val)).Phase (Live.low (Slot.check a.val)) x t ∧
    wordAt (checks s) (degree s r) (Slot.check a.val) voters =
      wordAt (checks s) (degree s r) (Slot.check a.val)
        (x (t+(Header.atLevel s (Slot.check a.val)).duration))

variable {u v w : Ink}
include ok
theorem once (pass : Volley room l u v) :
    wordAt (checks s) (degree s r) l v = canonical ok (readBand room l u) ∧
    readBand room l v = readBand room l u := by
  obtain ⟨time,voters,reserve,ready,_,stamp,uses⟩ := pass
  have elect : endorsements ok voters (readBand room l u) := by
    intro g k
    refine ⟨reserve,?_⟩
    intro a e
    obtain ⟨x,t,source,run,saved⟩ := uses a e
    have f := writeBack ok (readBand room l u) x
      (show Slot.check a.val < 40 by unfold Slot.check;omega) source run
    exact congrFun (congrFun (saved.trans f) g) k
  have same : wordAt (checks s) (degree s r) l v = canonical ok (readBand room l u) := by
    rw [stamp]
    exact selected ok ⟨s,0,305⟩ time ready voters _ elect
  refine ⟨same,(idempotent ok room v ?_).1⟩
  rw [same]
  simp [apart,differences]

theorem twice (first : Volley room l u v) (second : Volley room l v w) :
    wordAt (checks s) (degree s r) l w = canonical ok (readBand room l u) ∧
    readBand room l w = readBand room l u ∧ normalized room l w = normalized room l u := by
  have a := once ok room first
  have b := once ok room second
  have c := b.2.trans a.2
  refine ⟨b.1.trans (congrArg (canonical ok) a.2),c,?_⟩
  exact congrArg (fun z => Desk.narrow (s:=s) (a:=Solo s) z) c

end
end Gacs.Paper.Frontier.Ribbon

