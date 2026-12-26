module

public import Gacs.Paper.Frontier.RecoverMask
public import Gacs.Paper.Uniform.LiveRecoverEmpty

/-! §19.5. Compute the actual upper letter from the lower narrow ribbon, reading the low band at information addresses and the high band at check addresses. Every input is included. This is an executable functional specification, distinct from the physical sequence of gates. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Ribbon
open Gacs.Strong (Word)
open Twelve RS
open Gacs.Paper.Uniform Live
section
set_option synthInstance.maxSize 1024

open Live.Parity Live.Parity.Height Nineteen
set_option maxRecDepth 2400
variable {s : Level} {r : ℕ}

def wordAt (n d l : ℕ) (x : ℕ → ℕ → Bool) :
    Fin (n+2*4) → RS.Wire.Row d :=
  fun g k => x (RS.width d * g.val + k.val) (if g.val < n then Live.low l else Live.high l)

def direct (s : Level) (r u : ℕ)
    (room : Binary.width s.next+u+1 ≤ checks s * RS.width (degree s r))
    (l : ℕ) (x : ℕ → ℕ → Bool) : LetterRead.HeadWord s ⟨u,0⟩ :=
  let d := RS.Wire.decode (n:=checks s) (t:=4) (wordAt (checks s) (degree s r) l x)
  fun i => let c := cell (s:=s) (r:=r) (Fin.castLE room i); d c.1 c.2

def evaluator (s : Level) (r u : ℕ)
    (room : Binary.width s.next+u+1 ≤ checks s * RS.width (degree s r))
    (l : ℕ) (x : ℕ → ℕ → Bool) :=
  interpret s ⟨u,0⟩ (direct s r u room l x) (fun _ j => Fin.elim0 j)

noncomputable def corrected (room : Room s r) (l : ℕ) (x : ℕ → ℕ → Bool) :
    LetterRead.HeadWord s (Solo s) :=
  direct s r (Solo s).utility room l x

noncomputable def readBand (room : Room s r) (l : ℕ) (x : ℕ → ℕ → Bool) :=
  interpret s (Solo s) (corrected room l x) (WidthZero.empty _)

theorem readBand_eq (room : Room s r) (l : ℕ) (x : ℕ → ℕ → Bool) :
    readBand room l x = evaluator s r (Solo s).utility room l x := rfl

theorem noSignal (ok : Scale s.plan r) (room : Room s r) (l : ℕ) :
    corrected room l (fun _ _ => false) = (fun _ => false) := by
  funext i
  exact congrFun (congrFun (Recover.blankDecode (header_room s ok))
    (cell (Fin.castLE room i)).1) (cell (Fin.castLE room i)).2

theorem muted (ok : Scale s.plan r) (room : Room s r) (l : ℕ) :
    ¬Fourteen.seenLetter (Upper.alphabet s.next (Upper.aux s (Solo s)))
      (readBand room l (fun _ _ => false)) := by
  rw [readBand,noSignal ok]
  exact erased_hidden _

section Physical
variable {p : Tower} {n : ℕ} (ok : Scale p.plan r) (room : Room (p.lev n) r)
    (v : Block (p.floor n).S (p.lev n).Q)

noncomputable def bands (p : Tower) (n : ℕ) (v : Block (p.floor n).S (p.lev n).Q) :=
  fun i => (sites p n v i).narrow

theorem values :
    wordAt (checks (p.lev n)) (degree (p.lev n) r) Slot.util (bands p n v) =
      Recover.single ((utilPacket p n ok).read v) := by
  funext g k
  change _ = Stripes.stripe (Stripes.bundle (fun (_ : Fin 1) (j : Fin (RS.width (degree (p.lev n) r))) =>
    (sites p n v (RS.width (degree (p.lev n) r)*g.val+j.val)).narrow
      (if g.val < checks (p.lev n) then Live.low Slot.util else Live.high Slot.util))) 0 k
  rw [Stripes.stripe_bundle]
  rfl

theorem correction :
    corrected room Slot.util (bands p n v) = solvedHead ok room v := by
  funext i
  let z := cell (s:=p.lev n) (r:=r) (Fin.castLE room i)
  exact congrFun (congrFun (congrArg (RS.Wire.decode (n:=checks (p.lev n)) (t:=4)) (values ok v))
    z.1) z.2

theorem installedReads :
    readBand room Slot.util (bands p n v) = letter (wires p n ok room).reader.tracks v := by
  rw [readBand,correction ok,trialResult]
  exact exactRaw _ _ _ _

end Physical

end
end Gacs.Paper.Frontier.Ribbon

