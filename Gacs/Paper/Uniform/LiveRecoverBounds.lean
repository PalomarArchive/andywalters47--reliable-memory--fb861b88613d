module

public import Gacs.Paper.Uniform.LiveRecoverTest

/-! §19.5. All fixed field bounds, including the lower bound on both depths, are necessary and sufficient. The geometric head check follows separately. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Test
open Gacs.Strong (Word)
open Eleven Twelve Thirteen Fourteen
open Frontier.Binary
set_option synthInstance.maxSize 1024

def unit : Schema bit where
  check _ := .top
  legal w i := by
    exact ⟨fun _ => ⟨w i,funext (fun j => by
      have a : j.val = 0 := congrArg Fin.val (Subsingleton.elim (α:=Fin 1) j 0)
      change w i = w (i+j.val)
      rw [a,Nat.add_zero])⟩,fun _ => rfl⟩
  compact _ _ _ := trivial

def bound (n : ℕ) : Schema (number n) where
  check i := .upper i (Nat.clog 2 n) n
  compact _ _ h := ⟨h,Nat.le_pow_clog (by decide) n⟩
  legal w i := by
    rw [Gate.upper_ok]
    constructor
    · intro h
      exact ⟨⟨_,h⟩,funext fun j =>
        (Nat.testBit_ofBits (extract w i (Nat.clog 2 n))).trans (dite_eq_left j.isLt)⟩
    rintro ⟨v,h⟩
    change Nat.ofBits (extract w i (number n).width) < n
    rw [← h,Frontier.Binary.unpack]
    exact v.isLt

def exactDepth : Schema depth where
  check i := .both ((bound (healSpan+1)).check i)
    (.invert (.upper i (Nat.clog 2 (healSpan+1)) 1))
  compact i n h := ⟨(bound (healSpan+1)).compact i n h,h,
    Nat.one_le_pow _ _ (by decide)⟩
  legal w i := by
    rw [Gate.both_ok,Schema.legal,Gate.invert_ok,Gate.upper_ok]
    constructor
    · rintro ⟨⟨v,e⟩,l⟩
      have p : amount w i (Nat.clog 2 (healSpan+1)) = v.val :=
        (congrArg Nat.ofBits e.symm).trans (Frontier.Binary.unpack _ _)
      have a : 1 ≤ v.val := by omega
      exact ⟨⟨v.val,a,by omega⟩,e⟩
    rintro ⟨v,h⟩
    let a : Fin (healSpan+1) := ⟨v.val,Nat.lt_succ_of_le v.property.2⟩
    have p : amount w i (Nat.clog 2 (healSpan+1)) = a.val :=
      (congrArg Nat.ofBits h.symm).trans (Frontier.Binary.unpack _ a)
    exact ⟨⟨a,h⟩,not_lt_of_ge (v.property.1.trans_eq p.symm)⟩

variable {A : Type} {a : Format A}

def duo (k : Schema a) : Schema (both a) := by
  unfold both
  exact rename (seq k k) (fun y => ⟨fun j => if j then y.2 else y.1,rfl⟩)

def tags : Schema kind := by
  unfold kind
  exact rename (bound 8) (fun i => ⟨Parse.rank i,by fin_cases i <;> rfl⟩)

def addresses (s : Level) : Schema (Frontier.Binary.address s) := by
  unfold Frontier.Binary.address
  exact rename (bound _) (fun i => ⟨⟨(i.val:ℤ)-2*s.Q,by rw [Set.mem_Ico];omega⟩,
    by apply Fin.ext; dsimp only;omega⟩)

def pins : Schema pin := by
  unfold pin
  exact rename (bound _) (fun i => ⟨⟨(i.val:ℤ)-Twelve.reach,by rw [Set.mem_Icc];omega⟩,
    by apply Fin.ext; dsimp only;omega⟩)

end Gacs.Paper.Uniform.Live.Recover.Test

