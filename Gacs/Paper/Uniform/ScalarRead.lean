module

public import Gacs.Paper.Uniform.ScalarUpper

/-! §19.5. The mathematical letter reader commutes with packet erasure on every bit string, including its latent fallback. A clean input remains clean, which suffices for the reader round trip. -/

@[expose] public section

namespace Gacs.Paper.Uniform.WidthZero
open Twelve Frontier Twenty
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section
variable {s : Level} {a : Upper.Sizes}


variable (s : Level) (a : Upper.Sizes) (t : LetterRead.HeadWord s a)

theorem color : LetterRead.color s (thin a) t = LetterRead.color s a t := rfl
theorem draw : LetterRead.draw s (thin a) t = LetterRead.draw s a t := rfl

theorem letterRead (u : Packets s a.packet) (z : Packets s 0) :
    letter s a (LetterRead.raw s a t u) = LetterRead.raw s (thin a) t z := by
  have b : LetterRead.base s (thin a) t = LetterRead.base s a t := rfl
  simp only [LetterRead.raw,LetterRead.combine,b]
  cases LetterRead.base s a t with
  | none => exact vac _ _
  | some x =>
    rw [unique z]
    exact Prod.ext rfl (Prod.ext rfl
      (keep_join (s:=s) (a:=a) (LetterRead.util s a t) u))

theorem restored (v : Upper.Raw s a)
    (ok : v.2.1.kind = .vac → v = Upper.vacancy _ _) :
    LetterRead.raw s (thin a) (Live.Desk.narrow (s:=s) (a:=a) v) (empty s) = letter s a v := by
  rw [← letterRead s a (Live.Desk.narrow (s:=s) (a:=a) v) (Upper.project s a v.2).2,
    LetterRead.restored _ ok]


end
end Gacs.Paper.Uniform.WidthZero

