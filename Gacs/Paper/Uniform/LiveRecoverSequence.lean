module

public import Gacs.Paper.Uniform.LiveRecoverBand

/-! §19.5. Fixed instruction order for a Boolean check. Each expression saves its right child first. The guard proof tracks reads confined to the designated header. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Test
open Gacs.Strong (Word)
open Twelve Parity
variable {H s i j t a n u m b k r l : ℕ} {x : Parity.Trace}
set_option synthInstance.maxSize 1024

namespace Gate
def emit (k : ℕ) : Gate → List Tile
  | .top => [.op k .yes]
  | .upper s n b => [.test k s n b]
  | .invert x => x.emit k ++ [.op k .neg]
  | .fork f u v => (v.emit k ++ u.emit (k+1)) ++ [.op k (.pair f)]

def highest : Gate → ℕ
  | .top | .upper .. => 1
  | .invert x => x.highest
  | .fork _ u v => max (u.highest+1) v.highest

def length : Gate → ℕ
  | .top | .upper .. => 1
  | .invert x => x.length+1
  | .fork _ u v => v.length + u.length + 1

theorem length_emit (g : Gate) (k : ℕ) : (emit k g).length = g.length := by
  induction g generalizing k <;> simp [emit,length, *,Nat.add_assoc]

theorem base (g : Gate) : 1 ≤ g.highest := by
  induction g <;> simp only [highest] <;> omega

theorem nearby {g : Gate} {u v : Line} (h : g.fits H) (same : ∀ i < H, u i = v i) :
    apply u g = apply v g := by
  induction g with
  | top => rfl
  | upper s n b =>
    have a : s+n ≤ H := h.1
    have f : extract u s n = extract v s n := funext fun i => same _ (by omega)
    simp only [apply,amount,f]
    rfl
  | invert x ih => rw [apply,apply,ih h]
  | fork _ _ _ p q => rw [apply,apply,p h.1,q h.2]

theorem longer {g : Gate} (e : g.fits H) (h : H ≤ u) : g.fits u := by
  induction g with
  | top => trivial
  | upper _ _ _ => exact ⟨e.1.trans h,e.2⟩
  | invert _ ih => exact ih e
  | fork _ _ _ p q => exact ⟨p e.1,q e.2⟩
end Gate

def stops (H k t : ℕ) (g : Gate) := t+(g.emit k).length*duration H

def Before (H k : ℕ) (x : Trace) (t u : ℕ) :=
  ∀ i < H, ∀ j < k, ExternalBit j → x u i j = x t i j

theorem Before.agree (p : Before H k x t u) (e : 112 ≤ k) {g : Gate} (h : g.fits H) :
    Gate.apply (held x u) g = Gate.apply (held x t) g := by
  apply Gate.nearby h
  exact fun i l => p i l _ (show rawSlot < k by unfold rawSlot;omega) (by
    unfold ExternalBit;decide)

theorem keepSmall (f : Small) (e : reads H x t [.op k f]) :
    Before H k x t (t+duration H) :=
  fun _ h _ o a => logicSafe (f:=f) (Album.single (code:=issue H) e) h a (Nat.ne_of_lt o)

end Gacs.Paper.Uniform.Live.Recover.Test

