module

public import Gacs.Paper.Frontier.RecoverPort

/-! §19.1 → §19.5. The normalized material given to Legalize is the output header of the full reader, never just the corrected but unchecked control. Every subsequent read against at most four altered symbol positions returns the same upper letter. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Ribbon
open Gacs.Strong (Word)
open Twelve RS
noncomputable section
open scoped Classical
set_option synthInstance.maxSize 1024

open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
set_option maxRecDepth 3000

variable {s : Level} {r l : ℕ} (ok : Scale s.plan r) (room : Room s r)
  (z : Upper.Raw s (Solo s)) (w : Ink)

def canonical (ok : Scale s.plan r) (z : Upper.Raw s (Solo s)) :=
  (binaryCode (n:=checks s) (t:=4) (degree s r) (header_room s ok)).encode
    (Recover.single (scalarInput s r z))

def normalized (room : Room s r) (l : ℕ) (x : Ink) :=
  Desk.narrow (s:=s) (a:=Solo s) (readBand room l x)

theorem trueFront
    (near : apart 4 (wordAt (checks s) (degree s r) l w) (canonical ok z)) :
    corrected room l w = Desk.narrow (s:=s) (a:=Solo s) z := by
  have f : RS.Wire.decode (n:=checks s) (t:=4) (wordAt (checks s) (degree s r) l w) =
      Recover.single (scalarInput s r z) := by
    rw [RS.Wire.decode_exact (header_room s ok)]
    exact binary_corrects _ (header_room s ok) _ _ near
  refine Eq.trans ?_ (recover room z)
  funext i
  let k := cell (s:=s) (r:=r) (Fin.castLE room i)
  exact congrFun (congrFun f k.1) k.2

theorem repeatRead (clean : z.2.1.kind = .vac → z = Upper.vacancy _ _)
    (near : apart 4 (wordAt (checks s) (degree s r) l w) (canonical ok z)) :
    readBand room l w = z := by
  rw [readBand,trueFront ok room z w near]
  apply (exactRaw s (Solo s) _ (WidthZero.empty _)).trans
  have e := LetterRead.restored (s:=s) (a:=Solo s) z clean
  rw [WidthZero.unique (s:=s) (Upper.project s (Solo s) z.2).2] at e
  exact e

theorem idempotent {l' : ℕ} {x : Ink}
    (near : apart 4 (wordAt (checks s) (degree s r) l w) (canonical ok (readBand room l' x))) :
    readBand room l w = readBand room l' x ∧
    normalized room l w = normalized room l' x := by
  have e := repeatRead ok room _ _ (interpreted_solid _) near
  exact ⟨e,congrArg (fun y => Desk.narrow (s:=s) (a:=Solo s) y) e⟩

end
end Gacs.Paper.Frontier.Ribbon

