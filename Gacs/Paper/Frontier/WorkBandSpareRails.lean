module

public import Gacs.Paper.Frontier.WorkBandTallySlot

/-! §19.5. Each individual check code can only change its own two rails, and cannot change either after the final pulse. The guarantee includes staging and the rest of the paid slot. -/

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
    (b : Stretch j o lo hi pivot)

namespace Legal
variable {d : ℕ} {c : ℕ → ℕ → Time} {h : Fin 6} {u' : Fin 3}

open Pulse

theorem railLow {l : ℕ} (fit : l < 30) (lane : Bool) : Slot.box l lane < 60 := by
  cases lane <;> simp [Slot.box] <;> omega

theorem otherRails {l n : ℕ} (apart : l ≠ n) (lane other : Bool) :
    Slot.box l lane ≠ Slot.box n other := by
  cases lane <;> cases other <;> simp [Slot.box] <;> omega

theorem ordinarySpare (s : Level) (v : Fin 3)
    (limit : k < 60) (lo : k ≠ dst v) (hi : k ≠ (shape s v).dst)
    (z : ℕ) (past : z < (shape s v).duration) :
    ((shape s v).phase (dst v) z i).action k = .keep := by
  have ok : Shape.Safe k := by
    unfold Shape.Safe Parity.vacant Parity.left Parity.held Parity.ready Slot.boxes;omega
  rw [Shape.phase,thenJob]
  split
  · exact Parity.other _ lo
  apply Shape.off ok (Or.inl hi)
  unfold Shape.duration at past;omega

theorem encodeSpare {l : ℕ} (v : Fin 3) (site : i < j.s.Q)
    (small : l < 30) (lane : Bool)
    (spare : l ≠ Slot.check v.val ∨ 2*j.s.Q + 3*(shape j.s v).duration ≤ d) :
    sets ((localVisit j.s i).comp false Slot.decoded (Slot.check v.val) d)
      (Slot.box l lane) .keep := by
  apply setsOfSilent
  refine ⟨rfl,rfl,?_⟩
  have limit := railLow small lane
  change Systematic.quiet (putCheck j.s v d i) (Slot.box l lane)
  by_cases e : d < 2*j.s.Q
  · rw [staging v i e]
    exact ⟨rfl,Parity.other _ (by unfold Header.prepared;omega)⟩
  rw [unchangedWriter j.s i d 0 v,Syntax.execute,
    show (Header.atLevel j.s (Slot.check v.val)).N = j.s.Q from rfl,ite_eq_right e]
  dsimp only
  split
  next live =>
    have pay := (costCheck a j v).toDedicated
    let z := Syntax.stamp j.s.Q d / 3
    have active : z < (shape j.s v).duration := live.2
    have diff : l ≠ Slot.check v.val := spare.resolve_right (by unfold z Syntax.stamp at active;omega)
    exact ⟨(Pulse.dedicated pay z i site).1.2.2 _,ordinarySpare j.s v limit
      (otherRails diff _ false) (otherRails diff _ true) z active⟩
  exact ⟨rfl,rfl⟩

theorem decodeSpare {l : ℕ} (h : Fin 6) (site : i < j.s.Q)
    (small : l < 30) (different : l ≠ Slot.decoded) (lane : Bool) :
    sets ((localVisit j.s i).comp true (bank h) Slot.decoded d) (Slot.box l lane) .keep := by
  apply setsOfSilent
  have quiet := Ribbon.clockQuiet (t:=d) a.scale a.width (a.headerWidth j.n)
    (bank_small h) (by decide : Slot.decoded < 30) site
    (Or.inl ((railLow small lane).trans (by decide : 60 < 80))) (otherRails different lane false)
  exact ⟨rfl,rfl,quiet.1.2.2 _,quiet.2⟩

end Legal
end Cycle

end
end Gacs.Paper.Frontier.WorkBand
