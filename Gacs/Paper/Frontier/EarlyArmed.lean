module

public import Gacs.Paper.Frontier.EarlyDigits
public import Gacs.Paper.Frontier.LetterRead

/-! §§19.5 and 21.3. Only these digits of the corrected control word
are sufficient to establish the first-read condition. The remaining
control fields and the whole auxiliary tape may be arbitrary. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Start
open Eleven Twelve Thirteen Fourteen Nineteen Twenty Gacs.Paper.Uniform
open Strong (Word)
open Binary (bit depth timer both kind watch localData)
open Template.Eval (bears)
open scoped Classical
noncomputable section

variable {s : Level}


def armed (s : Level) (z : Word (Binary.width s)) :=
  (∀ i : Fin 3, bears z i.val (Kind.latent.strength.testBit i.val)) ∧
    bears z (atLocal s deathIndex) false ∧
    ∀ j g, bears z (atLocal s (waitIndex j g)) true

private theorem agree {n k : ℕ} {f : Word n} {a b : Bool}
    (l : bears f k a) (r : bears f k b) : a = b := by
  obtain ⟨_,p⟩ := l
  obtain ⟨_,q⟩ := r
  exact p.symm.trans q

theorem armedRead (x : Control.D s) (h : armed s (Binary.code x)) : Control.firstRead x := by
  refine ⟨?_,agree (death x) h.2.1,?_⟩
  · apply Binary.kind.inj
    funext i
    let k : Fin 3 := ⟨i.val,i.isLt⟩
    exact agree (Template.Eval.rank_bit x k) (h.1 k)
  · intro j g eq
    have high := agree (waitBit x j g) (h.2.2 j g)
    rw [eq] at high
    exact (by decide : ¬ (1:ℕ).testBit 28 = true) high

/-- The test is attained by the actual idle control word at every level. -/
theorem idleArmed (s : Level) (b : Bool) : armed s (Binary.code (idle s b).val) := by
  exact ⟨fun i => Template.Eval.rank_bit (idle s b).val i,
    death (idle s b).val,fun j g => by
      have k := waitBit (idle s b).val j g
      change bears _ _ (Gap15.growDelay.testBit 28) at k
      exact (show Gap15.growDelay.testBit 28 = true by decide) ▸ k⟩

theorem fallbackArmed (s : Level) : armed s (Binary.code (LetterRead.fallback s).val) := by
  exact ⟨fun i => Template.Eval.rank_bit (LetterRead.fallback s).val i,
    death (LetterRead.fallback s).val,fun j g => by
      have k := waitBit (LetterRead.fallback s).val j g
      change bears _ _ (Gap15.growDelay.testBit 28) at k
      exact (show Gap15.growDelay.testBit 28 = true by decide) ▸ k⟩

theorem decodedFirst {a : Upper.Sizes} (t : LetterRead.HeadWord s a)
    (ok : armed s.next (LetterRead.ctl s a t)) :
    Control.firstRead (LetterRead.fetch s a t) := by
  unfold LetterRead.fetch
  split
  next c => exact armedRead _ (c.choose_spec.symm ▸ ok)
  exact armedRead _ (fallbackArmed s.next)

end
end Gacs.Paper.Frontier.Start
