module

public import Gacs.Paper.Frontier.RainPaint

/-! §§13.3, 14.8 and 19.13. Each guarded call reads its operands at one of the local samples. A pulse may take different times on the two sides. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Ballot
open Eleven Twelve Thirteen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open scoped Classical
noncomputable section
set_option maxRecDepth 3600
set_option maxHeartbeats 1100000
variable {s : Level} {b : Bool} {i k t r n z : ℕ} {P : Tower}

variable {u : Fin 3}

def focus (a : Plane) : Plane := fun i k => if own k then a i k else false

namespace Beat
variable {old next : Plane} (h : Beat s u z old next) (size : z < (plan s u).duration)
  (safe : Pulse.safe s.Q (gate s u z))
include size safe

theorem writes (hi : i < s.Q) (ht : t < h.calls i) (ok : own k) :
    h.sample i (t+1) k = if h.age i t = 1 then
       actBit (Live.Caller.PulseIO.operand (h.event i t)) (h.sample i t k) ((gate s u z i).action k)
       else h.sample i t k := by
  obtain ⟨u,e,a,q⟩ := h.run i hi t ht
  rw [q,firingGate size u e ok ((safe _ hi).1.2.2 k),a]

theorem stays (hi : i < s.Q) (ok : own k) (off : (gate s u z i).action k = .keep)
    (ht : t ≤ h.calls i) : h.sample i t k = old i k := by
  induction t with
  | zero => rw [h.start i hi]
  | succ t ih =>
    rw [writes h size safe hi ht ok,off,actBit,ite_self,ih (by omega)]

theorem sourceBit (hi : i < s.Q) (ht : t < h.calls i) (live : h.age i t = 1)
    (r : Ref) (st : Pulse.stable s.Q i (gate s u z) r) :
    Live.Caller.PulseIO.operand (h.event i t) r = Parity.source (focus old) i r := by
  obtain ⟨ok,pos,bound,off⟩ := st
  rw [Pulse.addresses (x:=fun _ => focus old) (t:=0)]
  simp only [focus,ite_eq_left ok]
  cases side : r.1 with
  | none =>
    rw [Live.Caller.PulseIO.ground _ ok side,(h.run i hi t ht).2.2.1]
    have e : Pulse.cell i r = i := by simp [Pulse.cell,side]
    rw [e] at off ⊢
    exact stays h size safe hi ok off ht.le
  | some d =>
    have e : Pulse.cell i r = if d then i+1 else i-1 := by cases d <;> simp [Pulse.cell,side]
    rw [e] at bound off ⊢
    obtain ⟨l,u,cap,atU⟩ := h.read _ hi t ht live d (fun f => pos (by rw [side,f])) bound
    rw [Live.Caller.PulseIO.side _ ok side l,atU]
    exact stays h size safe bound ok off cap

theorem updated (hi : i < s.Q) (ok : own k) (on : (gate s u z i).action k ≠ .keep)
    (ht : t < h.calls i) (live : h.age i t = 1) :
    h.sample i (t+1) k = actBit (Parity.source (focus old) i) (old i k) ((gate s u z i).action k) := by
  rw [writes h size safe hi ht ok,ite_eq_left live]
  exact Pulse.depends ((safe i hi).2 k on).2 on (sourceBit h size safe hi ht live) _ _

include h
theorem result (hi : i < s.Q) (k : ℕ) :
    focus next i k = actBit (Parity.source (focus old) i) (focus old i k) ((gate s u z i).action k) := by
  by_cases off : (gate s u z i).action k = .keep
  · rw [off,actBit]
    by_cases ok : own k
    · simp only [focus,ite_eq_left ok]
      rw [← h.stop i hi]
      exact stays h size safe hi ok off le_rfl
    simp only [focus,ite_eq_right ok]
  have ok := ((safe i hi).2 k off).1
  have p : ∀ m ≤ h.calls i, (∃ w < m, h.age i w = 1) →
      h.sample i m k = actBit (Parity.source (focus old) i) (old i k) ((gate s u z i).action k) := by
    intro m
    induction m with
    | zero => rintro _ ⟨_,h,_⟩;omega
    | succ m ih =>
      rintro lim ⟨w,hw,e⟩
      by_cases hit : h.age i m = 1
      · exact updated h size safe hi ok off lim hit
      rw [writes h size safe hi lim ok,ite_eq_right hit]
      exact ih (by omega) ⟨w,lt_of_le_of_ne (by omega) (fun eq => hit (eq ▸ e)),e⟩
  have y := p _ le_rfl (h.passage i hi)
  rw [h.stop i hi] at y
  simpa only [focus,ite_eq_left ok] using y

end Beat

end
end Gacs.Paper.Frontier.Cradle.Ballot

