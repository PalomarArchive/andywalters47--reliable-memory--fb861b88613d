module

public import Gacs.Paper.Uniform.LiveRecoverRipple

/-! §19.5. One entire comparison on arbitrary old digits. All reading and arithmetic is on actual per-column narrow gates. Every surviving destination receives the same result, independently of all old scratch values. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Test
open Gacs.Strong (Word)
open Twelve Parity
variable {H s i j t a n u m b k r l : ℕ} {x : Parity.Trace}
set_option synthInstance.maxSize 1024

def gathered (H s n b k : ℕ) := stagesOf (checkTime H) (pulse H s n b k)

theorem leading (p : Plays H x t (checkTime H) (pulse H s n b k r)) :
    Plays H x t (Parity.scans H) (normalize H rawSlot (fun _ => s+r)) := by
  have q := p.block (g:=normalize H rawSlot (fun _ => s+r)) (u:=0) (v:=Parity.scans H)
    (by unfold checkTime;omega) (by
      intro z e
      funext j
      rw [pulse,zero_add,ite_eq_left e])
  rwa [Nat.add_zero] at q

theorem trailing (p : Plays H x t (checkTime H) (pulse H s n b k r)) :
    Plays H x (t+Parity.scans H) 5 (bitJob n b r k) := by
  apply p.block le_rfl
  intro z _
  funext j
  rw [pulse,ite_eq_right (by omega),Nat.add_sub_cancel_left]
  rfl

def digit (w : Line) (s n j : ℕ) := (amount w s n).testBit j

theorem update (p : Plays H x t (checkTime H) (pulse H s n b k r)) (e : i < H)
    (dest : onStack k) (inside : s+n ≤ H) :
    x (t+checkTime H) i k =
      majority (!digit (fun j => x t j rawSlot) s n r) (b.testBit r) (x t i k) := by
  rw [checkTime,← Nat.add_assoc,ripple (trailing p) e dest]
  have old := private_slot (k:=k) (leading p) e
    ⟨Or.inr (by unfold result;have := dest.1;omega),dest.2⟩
  rw [old,digit,amount,Nat.testBit_ofBits]
  by_cases h : r < n
  · rw [ite_eq_left h,dite_eq_left h,
      normalized (leading p) e (by omega) (by unfold External;decide)]
    rfl
  rw [ite_eq_right h,dite_eq_right h]
  rfl

theorem safeSource (p : Plays H x t (checkTime H) (pulse H s n b k r)) (e : i < H)
    (dest : onStack k) : x (t+checkTime H) i rawSlot = x t i rawSlot := by
  rw [checkTime,← Nat.add_assoc]
  refine Eq.trans ?_ (private_slot (leading p) e (by unfold External;decide : External rawSlot))
  apply (trailing p).unchanged (by decide) e
  intro z a
  have d := dest.1
  unfold bitJob cycle
  split_ifs <;> apply other <;> first | decide | (unfold rawSlot;omega)

theorem computed (p : Plays H x t ((H+1)*checkTime H) (gathered H s n b k))
    (dest : onStack k) (inside : s+n ≤ H) (cap : b ≤ 2^n) (e : i < H)
    (base : x t i k = false) :
    x (t+(H+1)*checkTime H) i k =
      decide (amount (fun j => x t j rawSlot) s n < b) := by
  let u := amount (fun j => x t j rawSlot) s n
  have step : ∀ r ≤ H+1, (∀ j < H, x (instant t (checkTime H) r) j rawSlot = x t j rawSlot) ∧
      x (instant t (checkTime H) r) i k = Process.borrow u b r := by
    intro r bound
    induction r with
    | zero => simp [instant,Process.borrow,Nat.mod_one,base]
    | succ r ih =>
      obtain ⟨same,bit⟩ := ih (by omega)
      have tick := part p (r:=r) bound
      rw [plusOne]
      constructor
      · exact fun j jd => (safeSource tick jd dest).trans (same j jd)
      have digits : amount (fun j => x (instant t (checkTime H) r) j rawSlot) s n = u :=
        congrArg Nat.ofBits (funext fun j => same (s+j.val) (by omega))
      rw [update tick e dest inside,digit,digits,bit,compared]
  exact (step (H+1) le_rfl).2.trans (finish _ cap (by omega : n ≤ H))

end Gacs.Paper.Uniform.Live.Recover.Test

