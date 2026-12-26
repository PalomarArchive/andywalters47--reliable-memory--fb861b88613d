module

public import Gacs.Paper.Uniform.LiveRecoverSequence

/-! §19.5. Fixed stack evaluation of the range validator. All live older values in lower registers survive each nested call. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Test
open Gacs.Strong (Word)
open Twelve Parity
variable {H s i j t a n u m b k r l : ℕ} {x : Parity.Trace}
set_option synthInstance.maxSize 1024

variable {g : Gate} {f : Small}
private theorem step (p : reads H x t [.op k f]) (low : 112 ≤ k) (high : k+1 < Slot.boxes)
    (u : i < H) : x (t+duration H) i k = f.value (x t i k) (x t i (k+1)) :=
  writtenOp ⟨low,by omega⟩ u (f:=f) (Album.single (code:=issue H) p) high

theorem retains (p : reads H x t (g.emit k)) : Before H k x t (stops H k t g) := by
  induction g generalizing k t with
  | top =>
    simpa only [stops,Gate.emit,List.length_singleton,one_mul] using keepSmall .yes p
  | upper s n b =>
    rw [stops,Gate.emit,List.length_singleton,one_mul]
    have e : Plays H x t (duration H) (check H s n b k) := Album.single (code:=issue H) p
    exact fun _ i _ l h => checkSafe e i h (Nat.ne_of_lt l)
  | invert g ih =>
    rw [Gate.emit] at p
    obtain ⟨a,b⟩ := Album.split p (positive H)
    rw [stops,Gate.emit,List.length_append,List.length_singleton,add_mul,one_mul,← Nat.add_assoc]
    exact fun _ h _ l e => (keepSmall .neg b _ h _ l e).trans (ih a _ h _ l e)
  | fork f v w a b =>
    rw [Gate.emit] at p
    obtain ⟨blocks,last⟩ := Album.split p (positive H)
    obtain ⟨r,l⟩ := Album.split blocks (positive H)
    rw [List.length_append,add_mul,← Nat.add_assoc] at last
    rw [stops,Gate.emit,List.length_append,List.length_singleton,add_mul,one_mul,← Nat.add_assoc,
      List.length_append,add_mul,← Nat.add_assoc]
    intro j e u lim good
    refine (keepSmall (.pair f) last j e u lim good).trans ?_
    exact (a l _ e _ (by omega) good).trans (b r _ e _ lim good)

theorem fired (p : reads H x t (g.emit k)) (h : g.fits H) (bottom : 112 ≤ k)
    (top : k+g.highest < Slot.boxes) (e : i < H) :
    x (stops H k t g) i k = Gate.apply (held x t) g := by
  induction g generalizing k t with
  | top =>
    rw [stops,Gate.emit,List.length_singleton,one_mul]
    exact step p bottom top e
  | upper s n b =>
    rw [stops,Gate.emit,List.length_singleton,one_mul]
    exact checkPass (Album.single (code:=issue H) p) e ⟨bottom,by omega⟩ h.1 h.2
  | invert g ih =>
    rw [Gate.emit] at p
    obtain ⟨a,b⟩ := Album.split p (positive H)
    rw [stops,Gate.emit,List.length_append,List.length_singleton,add_mul,one_mul,← Nat.add_assoc]
    rw [Gate.highest] at top
    have leg := ih a h bottom top
    unfold stops at leg
    rw [step b bottom (by have := g.base;omega) e,Small.value,leg,Gate.apply]
  | fork f v w a b =>
    rw [Gate.emit] at p
    obtain ⟨blocks,last⟩ := Album.split p (positive H)
    obtain ⟨r,l⟩ := Album.split blocks (positive H)
    rw [List.length_append,add_mul,← Nat.add_assoc] at last
    rw [stops,Gate.emit,List.length_append,List.length_singleton,add_mul,one_mul,← Nat.add_assoc,
      List.length_append,add_mul,← Nat.add_assoc]
    rw [Gate.highest] at top
    have cw := b r h.2 bottom (by omega)
    have cv := a l h.1 (by omega) (by omega)
    have still := retains l i e k (by omega) (by
      exact ⟨Or.inr (by unfold result;omega),by omega⟩)
    have clean := (retains r).agree bottom h.1
    unfold stops at cw cv still clean
    rw [step last bottom (by omega) e,Small.value,Small.out,still,cw,cv,clean,Gate.apply]
    rw [Bool.or_comm,Bool.and_comm]

end Gacs.Paper.Uniform.Live.Recover.Test

