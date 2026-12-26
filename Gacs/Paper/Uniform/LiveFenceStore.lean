module

public import Gacs.Paper.Uniform.LiveMailStore
public import Gacs.Paper.Uniform.LiveFenceSound

/-! §18.1. No other register need be intact. An indexed header survives
the storage modulus with matching in-range addresses even when another
part of that stamp is out of range. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Store
open Twelve

variable {s : Level} {k l : Bool} {f : Field} {m : Memory} {v : Letter}

private theorem pairGet {α : Type} (d : Digits α) (x : Bool → α) (b : Bool) :
    d.pair.get (d.pair.put x) b = d.get (d.put (x b)) := by
  simp only [Digits.pair,Digits.via,Digits.components]
  cases b <;> rfl

private theorem saved (h : keyed s v) : keyed s ((header s).optional.get
    ((header s).optional.put v)) := by
  cases v with
  | none => exact fun _ w => nomatch w
  | some z =>
    obtain ⟨same,small⟩ := h z rfl
    intro t eq
    simp only [Digits.optional,Bus.low_digit (by decide : 1 < 2),
      Bus.high_digit (by decide : 1 < 2),beq_iff_eq,Nat.one_ne_zero,ite_false,Option.some.injEq] at eq
    rw [←eq]
    simp only [indexed,header,Digits.via,Digits.components,number,Digits.bits,same]
    exact ⟨trivial,lt_of_le_of_lt ((Nat.mod_le _ _).trans (Nat.mod_le _ _)) small⟩

theorem savedSlot (p : Panel) (h : keyed s (m.rack k l f)) :
    keyed s ((load s p (store s m)).rack k l f) := by
  rw [load,Nat.mod_eq_of_lt (fits s m)]
  simp only [store,format,Digits.components,strip,replace,rack,pairGet,Digits.via]
  cases f <;> exact saved h

theorem savedRack (p : Panel) (call : Ten.Input Card)
    (out : m.rack = fencedRack s .guarded call) (k l : Bool) (f : Field) :
    keyed s ((load s p (store s m)).rack k l f) := by
  apply savedSlot
  rw [out]
  exact fun z hit => keyed_fence _ _ z (ageSeal_some hit).1

end Gacs.Paper.Uniform.Live.Store
