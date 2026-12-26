module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Frontier.RainPairGoal

/-! §§14.8 and 19.13. Fold signed addresses before issuing the relay or a gate. Each age allows repeated calls. -/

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

abbrev gate (s : Level) (u : Fin 3) (z : ℕ) := (plan s u).phase (dst u) z

theorem unfoldPaint {x : Ten.Input View} (atSite : slot s u i t x) :
    paint s u t x = firing (Gacs.Paper.Uniform.Live.Deck23.lanesOf s (ports x View.card) {}) x
      (Parity.Syntax.execute (plan s u) (dst u) t i (Emergence.start (tag s i t))) := by
  have l : HomeBand.localNeed ⟨s,x.center.head.addr,t,.color,false,.color,whole (Slot.vote u.val)⟩ =
      (⟨s,i,t,.color,false,.color,whole (Slot.vote u.val)⟩ : Need) := by
    dsimp only [HomeBand.localNeed]
    rw [atSite.2.2.1]
  rw [paint,HomeBand.write,l,Emergence.encode]
  simp only [Int.toNat_natCast];rfl

theorem copy {x : Ten.Input View} (job : slot s u i t x) (tick : t < 2*s.Q) (e : input x i = b) :
    paint s u t x Systematic.relay = b ∧
    paint s u t x Header.prepared = Start.LiftDigits.bit s.next i b := by
  rw [unfoldPaint job,Parity.Syntax.execute,ite_eq_left (show t < 2*(plan s u).N from tick)]
  have got := prep (s:=s) (Gacs.Paper.Uniform.Live.Deck23.lanesOf s (ports x View.card) {}) x i t
  exact ⟨got.1.trans e,got.2.trans (congrArg _ e)⟩

theorem Relay.given (row : Relay s u b) (hi : i < s.Q) (left : 2*i < k) (cap : k ≤ 2*s.Q)
    {m : Thread} (visible : row.sample i k m) :
    m Systematic.relay = b ∧ m Header.prepared = Start.LiftDigits.bit s.next i b := by
  induction i generalizing k m
  all_goals
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨x,job,src,old,rfl⟩ := row.previous _ hi k (by omega) _ visible
      refine copy job (by omega) ?_
      first
      | exact src rfl
      | rename_i i ih
        obtain ⟨on,t,l,r,p⟩ := old (Nat.succ_pos _)
        simp only [input,Nat.succ_ne_zero,ite_false,on,ite_true]
        exact (ih (by omega) (by omega) (by omega) p).1

theorem firingGate {x : Ten.Input View} (lim : z < (plan s u).duration)
    {a : ℕ} (short : a < 3) (atSite : slot s u i (2*s.Q+3*z+a) x)
    (ok : own k) (clear : (gate s u z i).move k = none) :
    paint s u (2*s.Q+3*z+a) x k =
      if a = 1 then actBit (Live.Caller.PulseIO.operand x)
        (x.center.old.narrow k) ((gate s u z i).action k)
      else x.center.old.narrow k := by
  have key := Pulse.gate (start:=0) (lo:=dst u) (i:=i) (s:=s)
    (t:=2*s.Q+3*z+a) (show (plan s u).N = s.Q from rfl) z lim
    (by unfold endAge; omega) (by unfold endAge; omega)
    (Emergence.start (tag s i (2*s.Q+3*z+a)))
  simp only [Nat.sub_zero,endAge,Nat.zero_add,Nat.add_right_inj] at key
  rw [unfoldPaint atSite,key]
  by_cases h : a = 1
  · rw [ite_eq_left h,ite_eq_left h]
    exact Live.Caller.PulseIO.pin x s _ ok clear
  rw [ite_eq_right h,ite_eq_right h]
  exact Live.Caller.PulseIO.pin x s {} ok rfl

end
end Gacs.Paper.Frontier.Cradle.Ballot

