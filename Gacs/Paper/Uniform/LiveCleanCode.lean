module

public import Gacs.Paper.Uniform.LiveDrawerOutput

/-! §§19.3, 19.11–12. The systematic information alone separates
upper letters. Every raw control field, utility bit, payload piece,
mailbox and the actual Rand bit is accounted for, even on words
that do not satisfy a legal configuration invariant. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Clean
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N k : ℕ}


abbrev Contents (s : Level) (a : Upper.Sizes) :=
  Strong.Word (Binary.width s.next + a.utility + 1) × Packets s a.packet

def information {a : Upper.Sizes} (z : Upper.Raw s a) : Contents s a :=
  (Desk.narrow z,(Upper.project s a z.2).2)

theorem unappend {j : ℕ} (a b : Strong.Word j) (f g : Strong.Word 1)
    (h : Fin.append a f = Fin.append b g) : a = b := by
  funext i
  have e := congrFun h (Fin.castAdd 1 i)
  rw [Fin.append_left,Fin.append_left] at e
  exact e

theorem separate (s : Level) (a : Upper.Sizes) :
    Function.Injective (information (s := s) (a := a)) := by
  intro z w h
  have bits : Desk.narrow z = Desk.narrow w := congrArg Prod.fst h
  let b := a.bus s
  have coin : z.1 = w.1 := by
    have g := congrFun bits (Fin.natAdd (Binary.width s.next + a.utility) (0 : Fin 1))
    simp only [Desk.narrow,Fin.append_right] at g
    exact g
  have main : Fin.append (Binary.code z.2.1) (b.utilityOfAux z.2.2) =
      Fin.append (Binary.code w.2.1) (b.utilityOfAux w.2.2) :=
    unappend _ _ (fun _ => z.1) (fun _ => w.1) bits
  have broad := congrArg Prod.snd h
  refine Prod.ext coin (Upper.separate s a (Prod.ext ?_ broad))
  exact congrArg (fun u => Fin.append u (fun _ : Fin b.tail => false)) main

abbrev Lower (s : Level) := Turn.Powered.Line s (slots Access.fixed s)
abbrev Letter (s : Level) := Upper.Raw s.next (slots Access.fixed s.next)
abbrev Reading (s : Level) := Contents s.next (slots Access.fixed s.next)


end
end Gacs.Paper.Uniform.Live.Systematic.Clean
