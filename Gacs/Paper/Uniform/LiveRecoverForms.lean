module

public import Gacs.Paper.Uniform.LiveRecoverBounds

/-! §19.5. Emission order of the installed record, as a sequence of bounded comparisons and conjunctions. Every comparison stays inside its assigned field. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Test
open Gacs.Strong (Word)
open Eleven Twelve Thirteen Fourteen
open Frontier.Binary
set_option synthInstance.maxSize 1024

local infixr:68 " ◇ " => seq

def clock (n : ℕ) : Schema (timer n) := by
  unfold timer
  exact rename (unit ◇ bound _) (fun d => ⟨⟨d.1,d.2⟩,rfl⟩)

def req : Schema Frontier.Binary.request := by
  unfold Frontier.Binary.request
  exact rename (unit ◇ bound _) (fun d => ⟨⟨d.1,d.2⟩,rfl⟩)

def decision : Schema result := by
  unfold result
  exact rename (unit ◇ duo unit ◇ unit) (fun d => ⟨⟨d.1,d.2.1,d.2.2⟩,rfl⟩)

def timing : Schema Frontier.Binary.watch := by
  unfold Frontier.Binary.watch
  exact rename (unit ◇ duo exactDepth ◇ duo unit ◇ clock p₁ ◇ duo tags ◇
      duo req ◇ bound _ ◇ unit)
    (fun ⟨a,b,c,d,e,f,g,h⟩ => ⟨⟨a,b,c,d,e,f,g,h⟩,rfl⟩)

def data : Schema localData := by
  unfold localData
  exact rename (timing ◇ (bound _ ◇ bound _ ◇ bound _ ◇ bound _) ◇
      (duo (duo (bound _)) ◇ bound _ ◇ bound _ ◇ bound _) ◇
      (unit ◇ unit ◇ duo exactDepth) ◇ duo (duo exactDepth) ◇ duo unit ◇ decision)
    (fun ⟨a,⟨b,c,d,e⟩,⟨f,g,h,i⟩,⟨j,k,l⟩,m,n,o⟩ => ⟨⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩,rfl⟩)

def core (s : Level) : Schema (Frontier.Binary.head s) := by
  unfold Frontier.Binary.head
  exact rename (tags ◇ addresses s ◇ bound _ ◇ unit ◇ unit)
    (fun ⟨a,b,c,d,e⟩ => ⟨⟨a,b,c,d,e⟩,rfl⟩)

def interior (s : Level) : Schema (Frontier.Binary.cell s) := by
  unfold Frontier.Binary.cell
  exact rename (core s ◇ duo unit ◇ duo unit ◇ bound _ ◇ unit ◇ bound _ ◇ bound _ ◇ pins)
    (fun ⟨a,b,c,d,e,f,g,h⟩ => ⟨⟨a,b,c,d,e,f,g,h⟩,rfl⟩)

def fields (s : Level) := interior s ◇ duo (addresses s) ◇ bound (100*s.U+1) ◇ data

def shaped (s : Level) := (fields s).check 0

theorem shapes (s : Level) (w : Line) :
    Gate.apply w (shaped s) = true ↔
    ∃ (c : Cell s) (g : Bool → Address s) (u : Fin (100*s.U+1)) (h : Control.Local),
      Fin.append ((Frontier.Binary.cell s).put c) (Fin.append
        ((both (Frontier.Binary.address s)).put g)
        (Fin.append ((number (100*s.U+1)).put u) (localData.put h))) =
          extract w 0 (Frontier.Binary.width s) := by
  rw [shaped,Schema.legal]
  exact ⟨fun ⟨⟨c,g,u,h⟩,e⟩ => ⟨c,g,u,h,e⟩,fun ⟨c,g,u,h,e⟩ => ⟨⟨c,g,u,h⟩,e⟩⟩

end Gacs.Paper.Uniform.Live.Recover.Test

