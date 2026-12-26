module

public import Gacs.Paper.Uniform.LiveCallerDelivered

/-! §19.7. At a control address the random pass explicitly prepares zero and each ordinary pass reads the right processor through the current visibility mask. The two following ages leave this prepared bit untouched even on a repeated call. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Caller
open Twelve Thirteen Seventeen Template Systematic
open scoped Classical Template.Eval Control
noncomputable section
variable {s : Level} {p : Access.Plan} {i : Ten.Input View}

open Parity Parity.Pulse Parity.Pulse.BusRun Twenty Live.Desk
open Last
namespace Ballots
variable {u j t r n : ℕ} {l : Option (Fin 3)}

def copyOrZero : Option (Fin 3) → Act
  | none => .fill false
  | some _ => .copy (some true,Live.Ribbon.cpt)

theorem load (e : PaidFor s) (l : Option (Fin 3)) (inside : j < Desk.stem Access.fixed s) :
    driver (job s j (pulseAt s l - 2)) Header.prepared (copyOrZero l) := by
  obtain ⟨_,d,v,_⟩ := times l e
  unfold driver
  rw [issued l j e (by omega) (by omega),Syntax.execute,
    ite_eq_left (show pulseAt s l - 2 - starts s l < 2*(panel s l).N by
      change _ < 2*s.Q;unfold pulseAt at *; omega)]
  have no := inside.ne
  cases l <;> simp only [need,BusRun.head,Syntax.prepareNarrow,Syntax.stop,Syntax.preparedBit,
    Int.toNat_natCast,Scope.number,no,inside,copyOrZero] <;>
    simp [write,Orders.act]

theorem stay (e : PaidFor s) (l : Option (Fin 3)) (j : ℕ)
    (lo : pulseAt s l - 2 < n) (hi : n ≤ pulseAt s l) :
    driver (job s j n) Header.prepared .keep := by
  obtain ⟨_,d,v,_⟩ := times l e
  unfold driver
  rw [issued l j e (by omega) (by omega)]
  by_cases c : n = pulseAt s l
  · have h : n - starts s l = Last.date (panel s l) j false := by
      change _ = 2*s.Q + 3*0 + 1;unfold pulseAt at *;omega
    rw [h,exactTick _ _ _ _ _ (by simp)]
    exact ⟨rfl,other _ (show Header.prepared ≠ Live.low (target l) by
      cases l with
      | none => decide
      | some l => fin_cases l <;> decide)⟩
  have k : n - starts s l = 2*(panel s l).N := by
    change _ = 2*s.Q; unfold pulseAt at *; omega
  rw [k,Syntax.execute,ite_eq_right (Nat.lt_irrefl _)]
  simp only [Syntax.stamp,Nat.sub_self,Nat.zero_mod,Nat.zero_ne_one,false_and,ite_false]
  exact ⟨trivial,trivial⟩

end Ballots

end
end Gacs.Paper.Uniform.Live.Caller

