module

public import Gacs.Paper.Uniform.LiveRecoverDark
public import Gacs.Paper.Frontier.RecoverWord

/-! §19.5. Executable inspection of the recovered header. Invalid words give a latent birth and preserve utility and Rand. Vacancy with Rand set uses the same fallback. Vacancy without Rand drops auxiliary data. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Ribbon
open Gacs.Strong (Word)
open Twelve RS
open Gacs.Paper.Uniform Live
section
set_option synthInstance.maxSize 1024

set_option maxRecDepth 2600
variable (s : Level) (a : Upper.Sizes)
variable (w : LetterRead.HeadWord s a)

def parsed : Control.D s.next :=
  (Recover.Parse.parse (s:=s.next) (LetterRead.ctl s a w)).getD (LetterRead.fallback s.next).val

theorem exactFetch : parsed s a w = LetterRead.fetch s a w := by
  rw [LetterRead.fetch,parsed]
  split
  · rename_i h
    rw [(Recover.Parse.characterizes _ h.choose).mpr h.choose_spec]
    rfl
  rename_i h
  cases g : Recover.Parse.parse (s:=s.next) (LetterRead.ctl s a w) with
  | none => rfl
  | some x => exact False.elim (h ⟨_,(Recover.Parse.characterizes _ x).mp g⟩)

def interpret (p : Twenty.Packets s a.packet) : Upper.Raw s a :=
  let b := LetterRead.draw s a w
  let v := (a.bus s).join (LetterRead.util s a w) p
  let z := parsed s a w
  if z.kind = .vac then
    if b then (true,(LetterRead.fallback s.next).val,v) else Upper.vacancy s.next _
  else (b,z,v)

private theorem unpackSome {l : Level} {k : ℕ} (b : Bool) (z : Occupied l) (v : Word k) :
    (b,z.val,v) = LetterRead.unpacked (LetterRead.write (some (b,z)) v) := rfl

theorem exactRaw (p : Twenty.Packets s a.packet) :
    interpret s a w p = LetterRead.raw s a w p := by
  rw [interpret,LetterRead.raw,LetterRead.combine,LetterRead.base,LetterRead.read,exactFetch]
  generalize LetterRead.fetch s a w = z
  by_cases h : z.kind = .vac
  · simp only [dite_eq_left h,ite_eq_left h]
    cases LetterRead.draw s a w <;> rfl
  simp only [dite_eq_right h,ite_eq_right h]
  exact unpackSome (l:=s.next) (LetterRead.draw s a w) ⟨z,h⟩ ((a.bus s).join (LetterRead.util s a w) p)

theorem malformed (bad : ¬∃ d, Binary.code d = LetterRead.ctl s a w)
    (p : Twenty.Packets s a.packet) :
    interpret s a w p =
      (LetterRead.draw s a w,(LetterRead.fallback s.next).val,(a.bus s).join (LetterRead.util s a w) p) := by
  rw [interpret,exactFetch,LetterRead.fetch,dite_eq_right bad]
  exact ite_eq_right (LetterRead.fallback s.next).property

theorem erased (p : Twenty.Packets s a.packet) :
    interpret s a (fun _ => false) p =
      (false,(LetterRead.fallback s.next).val,(a.bus s).join (fun _ => false) p) := by
  refine malformed s a _ ?_ p
  rintro ⟨d,h⟩
  exact Recover.Parse.impossible d (fun i => congrFun h i)

end
end Gacs.Paper.Frontier.Ribbon

