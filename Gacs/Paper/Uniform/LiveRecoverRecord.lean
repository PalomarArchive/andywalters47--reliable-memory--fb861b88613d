module

public import Gacs.Paper.Uniform.LiveRecoverAtoms

/-! §19.5. An executable parse of the whole deterministic control record. The last check is exactly legal address by kind. In particular, having a vacant kind does not exempt arbitrary data from the parser. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Parse
open Gacs.Strong (Word)
open Eleven Twelve Thirteen Fourteen
open Frontier.Binary
set_option synthInstance.maxSize 1024

local infixr:68 " ◇ " => product

def core (s : Level) : Parser (Frontier.Binary.head s) := by
  unfold Frontier.Binary.head
  exact iso (tag ◇ coord s ◇ bounded _ ◇ oneBit ◇ oneBit)
    (fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩) (by intro; rfl)

def interior (s : Level) : Parser (Frontier.Binary.cell s) := by
  unfold Frontier.Binary.cell
  exact iso (core s ◇ directions oneBit ◇ directions oneBit ◇ bounded _ ◇
      oneBit ◇ bounded _ ◇ bounded _ ◇ signed)
    (fun ⟨a,b,c,d,e,f,g,h⟩ => ⟨a,b,c,d,e,f,g,h⟩) (by intro; rfl)

def timing : Parser Frontier.Binary.watch := by
  unfold Frontier.Binary.watch
  exact iso (oneBit ◇ directions reach ◇ directions oneBit ◇ clock p₁ ◇ directions tag ◇
      directions handshake ◇ bounded _ ◇ oneBit)
    (fun ⟨a,b,c,d,e,f,g,h⟩ => ⟨a,b,c,d,e,f,g,h⟩) (by intro; rfl)

def data : Parser localData := by
  unfold localData
  exact iso (timing ◇ (bounded _ ◇ bounded _ ◇ bounded _ ◇ bounded _) ◇
      (directions (directions (bounded _)) ◇ bounded _ ◇ bounded _ ◇ bounded _) ◇
      (oneBit ◇ oneBit ◇ directions reach) ◇ directions (directions reach) ◇ directions oneBit ◇ decision)
    (fun ⟨a,⟨b,c,d,e⟩,⟨f,g,h,i⟩,⟨j,k,l⟩,m,n,o⟩ => ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩) (by intro; rfl)

def join (s : Level) (v : Cell s × (Bool → Address s) × Fin (100*s.U+1) × Control.Local) : Option (Control.D s) :=
  if l : Twelve.legal v.1.toHead then some ⟨v.2.2.2,⟨v.1,l⟩,v.2.1,v.2.2.1⟩ else none

def control (s : Level) : Parser (record s) := by
  unfold record
  refine conv (interior s ◇ directions (coord s) ◇ bounded _ ◇ data) (join s) ?_
  rintro ⟨c,f,u,l⟩ ⟨a,⟨x,h⟩,b,v⟩
  unfold join
  simp only [Prod.mk.injEq]
  split
  · rw [Option.some.injEq]
    constructor
    · intro g
      cases g
      exact ⟨rfl,rfl,rfl,rfl⟩
    rintro ⟨rfl,rfl,rfl,rfl⟩
    rfl
  rename_i z
  exact ⟨fun g => by contradiction, fun ⟨e,_⟩ => (z (e ▸ h)).elim⟩

def parse {s : Level} (w : Word (Frontier.Binary.width s)) := (control s).get w

theorem characterizes {s : Level} (w : Word (Frontier.Binary.width s)) (d : Control.D s) :
    parse (s:=s) w = some d ↔ Frontier.Binary.code d = w := (control s).exactRead w d

end Gacs.Paper.Uniform.Live.Recover.Parse

