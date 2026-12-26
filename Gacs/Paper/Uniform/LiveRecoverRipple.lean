module

public import Gacs.Paper.Uniform.LiveRecoverTrack

/-! §19.5. One borrow step in the narrow memory. The first four actions update scratch only. No same-pulse readback or reliance on initial scratch bits. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Test
open Gacs.Strong (Word)
open Twelve Parity
variable {H s i j t a n u m b k r l : ℕ} {x : Parity.Trace}
set_option synthInstance.maxSize 1024

abbrev onStack (k : ℕ) := 112 ≤ k ∧ k < Slot.boxes

def bitJob (n b r k : ℕ) : Job := fun z _ => cycle n b r k z

theorem ripple (p : Plays H x t 5 (bitJob n b r k)) (e : i < H) (dest : onStack k) :
    x (t+5) i k =
      majority (if r < n then !(x t i result) else true) (b.testBit r) (x t i k) := by
  have a : x (t+1) i save = true := by
    rw [p 0 (by decide) i e save (by decide)]
    simp [bitJob,cycle,written,actBit]
  have b0 : x (t+2) i ceiling = b.testBit r := by
    rw [p 1 (by decide) i e ceiling (by decide)]
    simp [bitJob,cycle,written,actBit]
  have f : x (t+2) i save = true := by
    rw [p 1 (by decide) i e save (by decide)]
    simp [bitJob,cycle,other _ (by decide : save ≠ ceiling),actBit,a]
  have g : x (t+2) i result = x t i result := by
    rw [p 1 (by decide) i e result (by decide)]
    simp only [bitJob,cycle,show ¬1=0 by decide,ite_false,ite_true,
      other _ (by decide : result ≠ ceiling),actBit]
    rw [p 0 (by decide) i e result (by decide)]
    simp [bitJob,cycle,other _ (by decide : result ≠ save),actBit]
  have inv : x (t+3) i inverseSlot = if r < n then !(x t i result) else true := by
    rw [p 2 (by decide) i e inverseSlot (by decide)]
    by_cases h : r < n <;> simp [bitJob,cycle,h,written,actBit,source,g,f]
  have cap : x (t+3) i ceiling = b.testBit r := by
    rw [p 2 (by decide) i e ceiling (by decide)]
    simp [bitJob,cycle,other _ (by decide : ceiling ≠ inverseSlot),actBit,b0]
  have old : x (t+3) i k = x t i k := by
    have prev : Plays H x t 3 (bitJob n b r k) :=
      fun z h => p z (by omega)
    apply prev.unchanged dest.2 e
    intro z hz
    have d := dest.1
    interval_cases z <;> simp [bitJob,cycle] <;>
      apply other <;> simp only [save,ceiling,inverseSlot] <;> omega
  have s0 : x (t+4) i save =
      majority (if r < n then !(x t i result) else true) (b.testBit r) (x t i k) := by
    rw [p 3 (by decide) i e save (by decide)]
    simp [bitJob,cycle,written,actBit,source,inv,cap,old]
  rw [p 4 (by decide) i e k dest.2]
  simp [bitJob,cycle,written,actBit,source,s0]

end Gacs.Paper.Uniform.Live.Recover.Test

