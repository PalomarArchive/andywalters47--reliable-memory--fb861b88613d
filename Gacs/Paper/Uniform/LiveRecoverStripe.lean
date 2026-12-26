module

public import Gacs.Paper.Uniform.LiveRecoverAccept
public import Gacs.Paper.Uniform.LiveParityHeaderWord
public import Gacs.Paper.Codec.Decode

/-! §19.5. The reader's single identity stripe passes on every received packet. Unpacking its ordered binary words is exactly the executable finite trial procedure, including its fallback. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover
open Gacs.Strong (Word)
open Twelve RS
noncomputable section
open scoped Classical
set_option synthInstance.maxSize 1024

variable {d n N : ℕ} {A B : Type}

theorem images (f : A → B) {u v : Block A N} (e : burst 2 4 u v) :
    burst 2 4 (f ∘ u) (f ∘ v) := by
  obtain ⟨l,w⟩ := e
  exact ⟨l,fun i h => w i (fun k => h (congrArg f k))⟩

variable (room : n+2*4+1 ≤ 2^RS.width d)

theorem binary (y : Block (Word (RS.width d)) (n+2*4)) :
    burst 2 4 y ((binaryCode d room).encode ((binaryCode d room).decode y)) := by
  let e := RS.bits d
  have h := images e (accepts (binaryPoints d room) (e.symm ∘ y))
  rw [← Function.comp_assoc,Equiv.self_comp_symm,Function.id_comp] at h
  change burst 2 4 y (e ∘ transmit (binaryPoints d room)
    (e.symm ∘ (e ∘ takeInfo 4 (repair (binaryPoints d room) (e.symm ∘ y) 4))))
  rw [← Function.comp_assoc e.symm,Equiv.symm_comp_self,Function.id_comp]
  exact h

open RS.Stripes
abbrev solo (n : ℕ) := Live.Parity.Header.identity n 1
def single (y : Block (Row 1 d) N) : Block (Word (RS.width d)) N := fun i => stripe (y i) 0
def collect (x : Word (RS.width d)) : Row 1 d := bundle (fun _ => x)

theorem splitOnly (v : Block (Row 1 d) N) : collect ∘ single v = v := by
  funext i
  apply RS.Stripes.equal
  intro j
  rw [Function.comp_apply,collect,stripe_bundle]
  exact congrArg (stripe (v i)) (Subsingleton.elim 0 j)

variable (y : Block (Row 1 d) (n+2*4))

theorem decode :
    single ((Stripes.code d (solo n) room).decode y) =
      (binaryCode d room).decode (single y) := by
  funext i
  simp only [single,Stripes.code,Stripes.decode,stripe_bundle]
  rfl

theorem encode (x : Block (Row 1 d) n) :
    single ((Stripes.code d (solo n) room).encode x) =
      (binaryCode d room).encode (single x) := by
  funext i
  simp only [single,Stripes.code,Stripes.encode,parallel,stripe_bundle]
  rfl

theorem automatic :
    burst 2 4 y ((Stripes.code d (solo n) room).encode ((Stripes.code d (solo n) room).decode y)) := by
  have h := binary room (single y)
  rw [← decode room y,← encode room] at h
  have v := images collect h
  rwa [splitOnly,splitOnly] at v

theorem bits :
    single ((Stripes.code d (solo n) room).decode y) = RS.Wire.decode (single y) := by
  rw [decode,RS.Wire.decode_exact room]

end
end Gacs.Paper.Uniform.Live.Recover

