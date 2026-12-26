module

public import Gacs.Paper.Uniform.LiveCallerAges

/-! §19.7. The actual local scalar operation for each ballot comes from the literal header program during its own paid window. No later pulse changes that systematic bit. -/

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

def panel (s : Level) (l : Option (Fin 3)) := Header.atLevel s (target l)

theorem dedicated (ok : Height.Scale s.plan r) (l : Option (Fin 3)) :
    Dedicated (panel s l) (Live.low (target l)) := by
  cases l with
  | none => exact (Pulse.draw ok).toDedicated
  | some l => exact (Pulse.header ok (hasSlot l)).toDedicated

def job (s : Level) (j n : ℕ) := (⟨s,j,305⟩ : Visit).compute (clock s n)

theorem issued (l : Option (Fin 3)) (j : ℕ) (e : PaidFor s)
    (lo : starts s l ≤ n) (hi : n < starts s l + fee s) :
    draw (job s j n) = Syntax.execute (panel s l) (Live.low (target l))
      (n-starts s l) j (Syntax.prepareNarrow (need s j (n-starts s l) l)) := by
  let u := need s j (n-starts s l) l
  have keep : ¬Syntax.preserve u := by
    cases l with
    | none => exact release _ rfl (.inr rfl)
    | some l => exact release _ rfl (.inl (hasSlot l))
  have hdr : Syntax.header u := by cases l <;> simp [u,need,BusRun.head,Syntax.header,Scope.number]
  unfold Last.draw job
  rw [window j l e lo hi]
  have h : scalarJob u (Recover.Receiver.program u).narrow = Syntax.narrow u := by
    rw [Recover.Receiver.off (show u.scope.number ≠ 7 by unfold Syntax.header at hdr;omega) (show ¬ Recover.Receiver.pending u from
      fun z => keep (.inl z.2.1)) (by unfold Syntax.header at hdr;omega) (by unfold Syntax.header at hdr;omega)]
    cases l <;> rfl
  change scalarJob u (Recover.Receiver.program u).narrow = _
  rw [h,Syntax.narrow,ite_eq_right keep,ite_eq_left hdr]
  cases l <;> simp only [Syntax.narrowHeader,u,need,BusRun.head,Int.toNat_natCast] <;> rfl

theorem fires (l : Option (Fin 3)) (j : ℕ) (e : PaidFor s) :
    driver (job s j (pulseAt s l)) (Live.low (target l)) (.copy (none,Header.prepared)) := by
  obtain ⟨_,d,v,_⟩ := times l e
  unfold driver
  rw [issued l j e (by omega) v]
  have u : pulseAt s l - starts s l = Last.date (panel s l) j false := by
    change starts s l + 2*s.Q + 1 - starts s l = 2*s.Q + 3*0 + 1
    omega
  rw [u,exactTick _ _ _ _ _ (by simp)]
  exact ⟨rfl,written _⟩

theorem later (e : PaidFor s) (ok : Height.Scale s.plan r) (pos : j < s.Q)
    (late : pulseAt s l < n) (stop : n < starts s l + fee s) :
    driver (job s j n) (Live.low (target l)) .keep := by
  have h : Last.date (panel s l) j false < n - starts s l := by
    change 2*s.Q + 3*0 + 1 < n - starts s l
    unfold pulseAt at late; omega
  unfold driver
  rw [issued l j e (by omega) stop]
  exact (afterTick (panel s l) _ j false _ (dedicated ok l) pos h).2

end Ballots

end
end Gacs.Paper.Uniform.Live.Caller

