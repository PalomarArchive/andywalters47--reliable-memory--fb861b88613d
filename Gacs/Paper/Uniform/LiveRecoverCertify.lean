module

public import Gacs.Paper.Uniform.LiveRecoverScope

/-! §19.5. Run the 191 instructions on the prefix actually used by the upper evaluator. All three flags agree at every address and no original information bit is overwritten. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Test
open Gacs.Strong (Word)
open Twelve Parity
variable {H s i j t a n u m b k r l : ℕ} {x : Parity.Trace}
set_option synthInstance.maxSize 1024

open Frontier
variable {q : Level}
def Report (q : Level) (H : ℕ) (w : Line) (v : Thread) :=
  v 112 = Gate.apply w (valid q) ∧ v 113 = Gate.apply w vacant ∧ v 114 = !(w (H-1))

theorem certify (p : Plays H x t (price H) (stage q H)) (room : Binary.width q ≤ H)
    (e : i < H) :
    Report q H (held x t) (x (t+price H) i) ∧ x (t+price H) i rawSlot = x t i rawSlot := by
  have a : (valid q).fits H := Gate.longer (validFits q) room
  have b : vacant.fits H := Gate.longer (vacantFits q) room
  have c : (noDraw H).fits H := ⟨by omega,by decide⟩
  have allP := window q p
  unfold quiz at allP
  obtain ⟨first,third⟩ := Album.split allP (positive H)
  obtain ⟨main,second⟩ := Album.split first (positive H)
  rw [List.length_append,add_mul,← Nat.add_assoc] at third
  have good := fired main a le_rfl (by rw [depth];decide) e
  have cleared := fired second b (by decide) (by decide) e
  have rand := fired third c (by decide) (by change 114+1 < Slot.boxes;decide) e

  have firstClear := retains main
  have secondClear := retains second
  have thirdClear := retains third
  unfold stops at firstClear secondClear thirdClear
  rw [firstClear.agree le_rfl b] at cleared
  rw [secondClear.agree (by decide) c,firstClear.agree le_rfl c,noDrawReads] at rand
  have clock : t+price H = stops H 114 (stops H 113 (stops H 112 t (valid q)) vacant)
      (noDraw H) := by
    simp only [stops,Gate.length_emit,size]
    change t + 191*duration H = t + 189*duration H + 1*duration H + 1*duration H
    omega
  rw [clock]
  exact ⟨⟨(thirdClear _ e 112 (by decide) (by unfold ExternalBit;decide)).trans
      ((secondClear _ e 112 (by decide) (by unfold ExternalBit;decide)).trans good),
      (thirdClear _ e 113 (by decide) (by unfold ExternalBit;decide)).trans cleared,rand⟩,
    (thirdClear _ e rawSlot (by decide) (by unfold ExternalBit;decide)).trans
      ((secondClear _ e rawSlot (by decide) (by unfold ExternalBit;decide)).trans
        (firstClear _ e rawSlot (by decide) (by unfold ExternalBit;decide)))⟩

end Gacs.Paper.Uniform.Live.Recover.Test

