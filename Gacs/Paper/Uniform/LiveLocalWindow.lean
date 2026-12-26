module

public import Gacs.Paper.Uniform.LiveLocalCopy
public import Gacs.Paper.Uniform.CopyPacket

/-! §§18.5,19.8–11. Each packet and each opposite-half
redundancy rail has a legal source and destination. The
additional disjoint window fits in the same physical Q. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable {Q d₀ d₁ d₂ : ℕ} {c : Copy} {w : Location}

variable {q ℓ z j₀ j₁ j₂ : ℕ} {back : Bool}

def partCopy (s : Level) (q ℓ z j : ℕ) (back : Bool) :=
  let c := unload s q ℓ z j
  if back then c.reverse else c

structure Fits (s : Level) (q ℓ z : ℕ) : Prop where
  valid : q < s.next.P
  lower : 0 < ℓ
  upper : ℓ < Slot.buffer
  endAt : z + span s ≤ s.Q

theorem columnsPos (s : Level) : 0 < columns s := by
  have a : s.next.P * columns s = s.Q := Fabric.physical s
  have b := (stages s).1
  by_contra! e
  have z : columns s = 0 := by omega
  rw [z,Nat.mul_zero] at a
  omega

theorem spanPos (s : Level) : 0 < span s :=
  Nat.mul_pos (Eleven.lengths s.plan s.n).2.2.1 (columnsPos s)

theorem bankSize {u : ℕ} (h : Fits s q ℓ z) (b : Bool) (e : u = Slot.box ℓ b) :
    1 < u ∧ u < 58 := by
  have p := h.upper
  have q := h.lower
  unfold Slot.buffer at p
  subst u
  cases b <;> simp [Slot.box] <;> omega

theorem slim {u v w : ℕ} (r : u+w ≤ s.Q) : Extent w s.Q (lane v u) :=
  ⟨by change 0 < 1;decide,one_dvd _,by change u+w/1 ≤ s.Q;simpa using r⟩

theorem sideSize {b : ℕ} (e : b < s.next.P) : b*columns s + columns s ≤ s.Q := by
  rw [← Nat.succ_mul]
  exact (Nat.mul_le_mul_right _ e).trans_eq (Fabric.physical s)

theorem unloadable (g : Fits s.next q ℓ z) (j : ℕ) :
    Ready s (unload s.next q ℓ z j) := by
  have a := sideSize g.valid
  have b := g.endAt
  have c := high_room s.next
  have e : 3*span s.next ≤ s.next.Q := Fabric.three_windows s.next
  have lo : 1 < low ℓ ∧ low ℓ < 58 := bankSize g false rfl
  have hi : 1 < high ℓ ∧ high ℓ < 58 := bankSize g true rfl
  have f : Allocated s (.bank (high ℓ)) := by change high ℓ < 60;omega
  unfold unload
  dsimp only
  split
  · refine ⟨⟨?_,slim b,Or.inr rfl,spanPos s.next,?_⟩,e,by simp [buffer],?_⟩
    · refine ⟨(Eleven.lengths s.next.plan s.next.n).2.2.1,dvd_mul_right _ _,?_⟩
      change q*columns s.next + span s.next / s.next.P ≤ s.next.Q
      rw [show span s.next / s.next.P = columns s.next from Fabric.block_size s.next]
      exact a
    · exact ⟨rfl,by change low ℓ < 60;omega,by simp [lane]⟩
    exact fun eq => lo.2.ne (Place.bank.inj eq)
  let offset := if j == 1 then 0 else columns s.next
  have u : z+offset+columns s.next ≤ s.next.Q := by unfold offset;split <;> omega
  let left := Slot.box Slot.redun (j != 1)
  have p : left ≤ 1 := by unfold left;cases (j != 1) <;> decide
  exact ⟨⟨slim a,slim u,Or.inr rfl,columnsPos s.next,
    ⟨show left < 60 by omega,f,fun y => (p.trans_lt hi.1).ne (Place.bank.inj y)⟩⟩,
    by change 3*columns s.next ≤ s.next.Q;omega,fun y => (by have q := (show left = 58 from Place.bank.inj y);omega),
    fun y => hi.2.ne (Place.bank.inj y)⟩

theorem ready (g : Fits s.next q ℓ z) (j : ℕ) (back : Bool) :
    Ready s (partCopy s.next q ℓ z j back) := by
  have h := unloadable g j
  cases back
  · exact h
  exact ⟨⟨h.right,h.left,h.narrow.symm,h.positive,
    ⟨h.wired.sink,h.wired.source,h.wired.separate.symm⟩⟩,h.short,h.dstFree,h.srcFree⟩

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

