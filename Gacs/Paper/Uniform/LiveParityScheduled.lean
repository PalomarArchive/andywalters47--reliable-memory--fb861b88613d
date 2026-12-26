module

public import Gacs.Paper.Uniform.LiveParityParallel
public import Gacs.Paper.Uniform.LiveRibbonSpan

/-! §19.11. Extract every pure coding window from a
segment of the actual Process job selected by the active columns.
The only trace inputs are the two earlier correct argument reads
and the same input hypotheses on the other colonies. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}

open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open scoped Classical Template.Eval
namespace Pulse.BusRun
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {D : Seed s}
    {x : ℤ} {z : ℕ} {y : Wave.Triple s}

open Systematic.Repair
variable {root : Turn.seat s.next x = 0}

theorem booked {U : Need} (b : i < s.next.Q) (md : p.mode = .guarded)
    (base : Turn.seat s.next x = 0)
    (cl : Turn.rowAt D.paint (Turn.Powered.controls (D.line v t)) t)
    (run : s.next.compute ≤ Desk.Wave.count s.next i t)
    (last : Desk.Wave.count s.next i t + 1 < s.next.U)
    (vote : Desk.Wave.count s.next i t + 1 ≠ s.next.process)
    (job : Access.job p (D.site v x t i).blur = {pending := some U}) :
    Booked p (D.site v x t i).blur U := by
  have a : Wave.inside s.next i := ⟨by omega,by omega⟩
  have now : (current (D.site v x t i).blur).head.age = Desk.Wave.count s.next i t :=
    (Seed.located cl base a).2.trans (Nat.mod_eq_of_lt (by omega))
  have cut : Access.cut (D.site v x t i).blur = false := by
    rw [Access.cut,decide_eq_false_iff_not]
    intro e
    have y : (current (D.site v x t i).blur).head.age = s.next.U-1 := e.1.1
    omega
  refine ⟨md,shown cl _ _,?_,by rw [now];exact run,by rw [now];exact vote,cut,job⟩
  change decide ((D.site v x t i).data.center.2.1.kind = .member) = true
  exact decide_eq_true (Seed.member cl _ _)

/-- A request before Process owns the narrow rail. From Process on the caller supplies the rail. -/
theorem issue {U : Need} (b : i < s.next.Q) (md : p.mode = .guarded)
    (base : Turn.seat s.next x = 0)
    (cl : Turn.rowAt D.paint (Turn.Powered.controls (D.line v t)) t)
    (run : s.next.compute ≤ Desk.Wave.count s.next i t)
    (last : Desk.Wave.count s.next i t + 1 < s.next.U)
    (vote : Desk.Wave.count s.next i t + 1 ≠ s.next.process)
    (job : Access.job p (D.site v x t i).blur = {pending := some U})
    (rail : s.next.process ≤ Desk.Wave.count s.next i t → (∀ b, U.scope ≠ .payload b) →
      Railed p (D.site v x t i).blur U := by omega) :
    Issued p (D.site v x t i).blur U := by
  have B := booked b md base cl run last vote job
  refine ⟨B,fun np => ?_⟩
  by_cases late : s.next.process ≤ Desk.Wave.count s.next i t
  · exact rail late np
  have a : Wave.inside s.next i := ⟨by omega,by omega⟩
  have now : (current (D.site v x t i).blur).head.age = Desk.Wave.count s.next i t :=
    (Seed.located cl base a).2.trans (Nat.mod_eq_of_lt (by omega))
  have young : (current (D.site v x t i).blur).head.age < s.next.process := by rw [now];omega
  exact B.railed (fun w => (Nat.lt_irrefl _
    ((le_trans (Nat.le_add_right _ _) w.1).trans_lt young)))

variable (h : Colonies v D) (reads : TwoReads v D root y)
    (md : p.mode = .guarded)
include h reads md

theorem onSpan {n N off : ℕ} {g : TableAt}
    (w : SpanAt v y n N g) (U : ℕ → ℕ → Need) (time : off+fee s.next ≤ N)
    (job : ∀ i z : ℕ, z < fee s.next → g (i:ℤ) (off+z) = {pending := some (U i z)})
    (rail : ∀ i < s.next.Q, ∀ t, n+off ≤ Desk.Wave.count s.next i t →
      Desk.Wave.count s.next i t < n+off+fee s.next →
      Desk.Wave.count s.next i t + 1 < s.next.U →
      Turn.rowAt D.paint (Turn.Powered.controls (D.line v t)) t →
      Booked p (D.site v x t i).blur (U i (Desk.Wave.count s.next i t-(n+off))) →
      (∀ b, (U i (Desk.Wave.count s.next i t-(n+off))).scope ≠ .payload b) →
      Railed p (D.site v x t i).blur (U i (Desk.Wave.count s.next i t-(n+off))) := by
        intro _ _ _ _ _ _ _ _ np
        exact (np _ rfl).elim) :
    callsAt v D x (n+off) U := by
  intro i b t l e
  have r : Wave.inside s.next i := ⟨by omega,by omega⟩
  let k := Desk.Wave.count s.next i t
  have m : k = n+off+(k-(n+off)) := by unfold k;omega
  have q : LocalCopy.active s.next k := by
    rw [m,Nat.add_assoc]
    exact w.paid (by unfold k;omega)
  have z := LocalCopy.lengths _ q
  have paid : LocalCopy.during s.next i k t := by
    have u := stages s.next
    unfold LocalCopy.during date k
    unfold k Desk.Wave.count at z
    unfold Desk.Wave.count
    omega
  have cl := (h.sound t (by have := paid.time r (by omega);omega) (paid.late q)).clock
  have task : Access.job p (D.site v x t i).blur =
      {pending := some (U i (Desk.Wave.count s.next i t-(n+off)))} := by
    rw [LocalCopy.issued h reads r q paid,m,Nat.add_assoc,w.row _ (by unfold k;omega) _ r]
    exact job i (k-(n+off)) (by unfold k;omega)
  have vote : k + 1 ≠ s.next.process := by have := q.1;unfold k at *;omega
  exact ⟨cl,issue b md root cl z.1 z.2 vote task
    (fun _ np => rail i b t l e z.2 cl (booked b md root cl z.1 z.2 vote task) np)⟩


end Pulse.BusRun

end
end Gacs.Paper.Uniform.Live.Parity
