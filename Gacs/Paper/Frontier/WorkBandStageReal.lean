module

public import Gacs.Paper.Frontier.WorkBandCheckBeat

/-! §19.5. A real staging call writes exactly the low decoded digit through the end of the prefix, and zero beyond that. The decoded register itself is idle throughout the staging interval. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Cycle
open Stage.Pending Loading


open Live.Parity.Height Live.Recover
open scoped Control
variable {installed : Literal (Receiver.plan 305) 128} {g : Goal} {K : ℕ}
    (a : Assembly.Sized g K installed) {δ : ℝ} (j : Stage a.design δ)
    {floorAge topAge : ℕ} (b : Serving.Deck j o lo hi pivot floorAge)

namespace Legal
variable {d : ℕ} {c : ℕ → ℕ → Time} {h : Fin 6} {u' : Fin 3}

open Pulse

def stageBit (s : Level) (i : ℕ) : Act :=
  if i ≤ Desk.stem Access.fixed s then .copy (none,36) else .fill false

theorem staging {s : Level} (v : Fin 3) (i : ℕ) (early : d < 2*s.Q) :
    putCheck s v d i = write Header.prepared (stageBit s i) := by
  rw [unchangedWriter s i d 0 v,Syntax.execute,
    show (Header.atLevel s (Slot.check v.val)).N = s.Q from rfl,ite_eq_left early]
  simp only [Syntax.prepareNarrow,Syntax.preparedBit,scheduledCheck,Scope.number,ite_true,
    show ¬(0:ℕ) = 6 by decide,ite_false]
  rfl

theorem bufferIdle {s : Level} (v : Fin 3) (i : ℕ) (early : d < 2*s.Q) :
    silentAt Receiver.program ((localVisit s i).comp false Slot.decoded (Slot.check v.val) d) 36 := by
  refine ⟨rfl,rfl,?_⟩
  change Systematic.quiet (putCheck s v d i) 36
  rw [staging v i early]
  exact ⟨rfl,other _ (by decide)⟩

include b

theorem stageActual (h : Fin 6) (v : Fin 3) (site : i < j.s.Q)
    (date : lo < u) (fin : t ≤ hi)
    (call : PhysicalRead j.A (point j o i) u t)
    (beginAt : writeAge j.s h v ≤ heightAt j o i u)
    (before : heightAt j o i u < pulseStart j.s h v) :
    Serving.plane j o t i Header.prepared =
      if i ≤ Desk.stem Access.fixed j.s then Serving.plane j o u i 36 else false := by
  obtain ⟨left,mid,last⟩ := stageEdges a j b h v
  let d := heightAt j o i u-writeAge j.s h v
  have early : d < 2*j.s.Q := by unfold pulseStart Pulse.endAge at before;unfold d;omega
  have step := writeVisit (i:=i) j.s h v b.room beginAt (by omega)
  have effect := writePulse (k:=Header.prepared) a j b site date fin call
    (left.trans beginAt) (by omega) step (by unfold own Header.prepared;omega)
  rw [staging v i early,Parity.written] at effect
  have op : inputs (Serving.insidePort j.s i) (stageBit j.s i) := by
    unfold stageBit
    split
    · exact ⟨Or.inl (by decide),by simp,site⟩
    trivial
  rw [effect rfl op,stageBit]
  split <;> rfl

end Legal
end Cycle

end
end Gacs.Paper.Frontier.WorkBand



