module

public import Gacs.Paper.Uniform.LiveRecoverRecord

/-! §19.5. A binary record cannot be all zero because each protected depth starts at one. This distinguishes an erased bus from the encoded vacancy. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Parse
open Gacs.Strong (Word)
open Eleven Twelve Thirteen Fourteen
open Frontier.Binary
set_option synthInstance.maxSize 1024

def dark {n : ℕ} (v : Word n) := ∀ i, v i = false

variable {m n : ℕ} {u : Word m} {v : Word n}

theorem first (e : dark (Fin.append u v)) : dark u := fun i =>
  (Fin.append_left u v i).symm.trans (e _)

theorem last (e : dark (Fin.append u v)) : dark v := fun i =>
  (Fin.append_right u v i).symm.trans (e _)

theorem bitsZero (e : dark u) : Nat.ofBits u = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit,Nat.testBit_ofBits]
  split
  · exact e _
  rfl

theorem noDepth (z : Depth) : ¬dark (depth.put z) := by
  intro h
  have q : Nat.ofBits (depth.put z) = z.val := Frontier.Binary.unpack _
    ⟨z.val,Nat.lt_succ_of_le z.property.2⟩
  have bad := q.symm.trans (bitsZero h)
  exact Nat.not_succ_le_zero _ (bad ▸ z.property.1)

theorem noWatch (z : Control.Watch) : ¬dark (Frontier.Binary.watch.put z) := by
  intro h
  unfold Frontier.Binary.watch at h
  exact noDepth (z.depth false) (first (first (last h)))

theorem noData (z : Control.Local) : ¬dark (localData.put z) := by
  intro h
  unfold localData at h
  exact noWatch z.toWatch (first h)

theorem impossible {s : Level} (z : Control.D s) : ¬dark (Frontier.Binary.code z) := by
  intro h
  unfold Frontier.Binary.code record at h
  exact noData z.toLocal (last (last (last h)))

theorem empty (s : Level) : parse (s:=s) (fun _ => false) = none := by
  cases e : parse (s:=s) (fun _ => false) with
  | none => rfl
  | some d => exact False.elim (impossible d (fun i =>
      congrFun ((characterizes _ d).mp e) i))

end Gacs.Paper.Uniform.Live.Recover.Parse

