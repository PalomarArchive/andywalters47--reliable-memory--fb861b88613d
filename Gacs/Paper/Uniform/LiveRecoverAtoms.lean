module

public import Gacs.Paper.Uniform.LiveRecoverParser

/-! §19.5. Local scalar decoding rejects overflow and invalid depth zero. All eight kind patterns are used. Sign offsets undo exactly the fixed binary layout. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Parse
open Gacs.Strong (Word)
open Eleven Twelve Thirteen Fourteen
open Frontier.Binary
set_option synthInstance.maxSize 1024

def rank (i : Fin 8) : Kind :=
  match i.val with
  | 0 => .vac
  | 1 => .latent
  | 2 => .germ
  | 3 => .channel false
  | 4 => .channel true
  | 5 => .growth false
  | 6 => .growth true
  | _ => .member

def tag : Parser kind := by
  unfold kind
  exact iso (bounded 8) rank (by intro i; fin_cases i <;> rfl)

def coord (s : Level) : Parser (Frontier.Binary.address s) := by
  unfold Frontier.Binary.address
  exact iso (bounded _) (fun i => ⟨(i.val:ℤ) - 2*s.Q,by
    rw [Set.mem_Ico]; omega⟩) (by intro i; apply Fin.ext; dsimp only; omega)

def signed : Parser pin := by
  unfold pin
  exact iso (bounded _) (fun i => ⟨(i.val:ℤ) - Twelve.reach,by
    rw [Set.mem_Icc]; omega⟩) (by intro i; apply Fin.ext; dsimp only; omega)

def nonzero (i : Fin (healSpan+1)) : Option Depth :=
  if l : 1 ≤ i.val then some ⟨i.val,l,by omega⟩ else none

def reach : Parser depth := by
  unfold depth
  refine conv (bounded _) nonzero ?_
  intro i y
  unfold nonzero
  split
  · rw [Option.some.injEq]
    exact ⟨fun h => Fin.ext (congrArg Subtype.val h.symm),
      fun h => Subtype.ext (congrArg Fin.val h.symm)⟩
  rename_i e
  exact ⟨fun g => by contradiction, fun g => (e ((congrArg Fin.val g) ▸ y.property.1)).elim⟩

def clock (n : ℕ) : Parser (timer n) := by
  unfold timer
  exact iso (product oneBit (bounded _)) (fun d => ⟨d.1,d.2⟩) (by intro; rfl)

def handshake : Parser Frontier.Binary.request := by
  unfold Frontier.Binary.request
  exact iso (product oneBit (bounded _)) (fun d => ⟨d.1,d.2⟩) (by intro; rfl)

def decision : Parser result := by
  unfold result
  exact iso (product oneBit (product (directions oneBit) oneBit))
    (fun d => ⟨d.1,d.2.1,d.2.2⟩) (by intro; rfl)

end Gacs.Paper.Uniform.Live.Recover.Parse

