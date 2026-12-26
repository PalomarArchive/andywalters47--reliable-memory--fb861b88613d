module

public import Gacs.Paper.Uniform.LiveRecoverAssign

/-! §19.1. One reduction sweep reads the old weighted word, then two directed scans distribute the resulting field element to every simultaneous trial column. Both register transfers are charged. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Tree
open Gacs.Strong (Word)
open Twelve RS Parity
variable {d n t k m i j : ℕ}
set_option synthInstance.maxSize 1024

variable {g N w : ℕ} {x : Trace} {u : Expr} {a b : Register}

abbrev fieldSum (n w : ℕ) := Parity.span (n*w) + Parity.scans (n*w)

def distribute (n w : ℕ) (a : Register) : Job :=
  thenJob (Parity.span (n*w)) (Parity.sweep (n*w) pending.val true (Parity.collect w n))
    (thenJob (Parity.charge w) (Parity.place result pending.val)
      (thenJob (Parity.scans (n*w)) (normalize (n*w) pending.val (fun i => i%w))
        (Parity.place result a.val)))

def delay (n w : ℕ) := Parity.span (n*w) +
  (Parity.charge w + (Parity.scans (n*w) + Parity.charge w))

abbrev Spreads (d n : ℕ) (x : Trace) (t : ℕ) (a : Register) :=
  Plays (widthOf d n) x t (delay n (RS.width d)) (distribute n (RS.width d) a)

theorem place95 (p : Plays N x t (Parity.charge w) (Parity.place result k))
    (e : i < N) (h : k < Slot.boxes) (diff : result ≠ k) :
    x (t+Parity.charge w) i k = x t i result := by
  obtain ⟨z,b⟩ := Nat.exists_eq_succ_of_ne_zero (charged w).ne'
  have v := p z (by omega) i e k h
  rw [Parity.place,written] at v
  rw [b]
  exact v.trans (Plays.unchanged (f:=Parity.place result k)
    (fun u l => p u (by omega)) (by decide) e (fun _ _ => other _ diff))

theorem Spreads.all (p : Spreads d n x t a) (clean : External a.val) (g : Fin n) :
    slot d n x (t+delay n (RS.width d)) a g = Wire.total (slot d n x t pending) := by
  obtain ⟨first,next⟩ := split_run p
  obtain ⟨second,next⟩ := split_run next
  obtain ⟨third,last⟩ := split_run next
  have total (j : Fin (RS.width d)) :
      x (t+Parity.span (widthOf d n)) j.val result =
        Wire.total (slot d n x t pending) j := by
    have h := collected first (b:=0) (by omega) le_rfl j (Nat.zero_lt_of_lt g.isLt)
    rw [Nat.zero_add] at h
    apply h.trans
    apply congrFun
    apply congrArg Wire.total
    funext i k
    simp only [strip,slot,sheet,window,Nat.add_zero,Nat.mul_comm i.val,Nat.add_comm]
  funext j
  have f : RS.width d*g.val+j.val < widthOf d n := by have := bounds g d;omega
  have q : j.val < widthOf d n := by have := bounds g d;omega
  have off : result ≠ a.val := by have := clean.1;unfold carrier result at *;omega
  have m : (RS.width d*g.val+j.val)%RS.width d = j.val := by
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]
  have replay := normalized third f (by exact m.le.trans_lt q) (by unfold External;decide)
  rw [m] at replay
  rw [delay,← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc]
  exact (place95 last f clean.2 off).trans (replay.trans
    ((place95 second q (by decide) (by decide)).trans (total j)))

end Gacs.Paper.Uniform.Live.Recover.Tree

