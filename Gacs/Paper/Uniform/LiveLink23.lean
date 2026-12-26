module

public import Gacs.Paper.Uniform.LiveEffects23
public import Gacs.Paper.Uniform.LiveCallerIdle

/-! The rails of one early call, for any occupied cell and any three cards. A move reads
the lane place of a neighbour that is really there: a hidden neighbour shows no letters. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.Line23
open Twelve Seventeen Template Access Mail
open scoped Classical Template.Eval
noncomputable section
set_option maxHeartbeats 400000

variable {s : Level} (v : Ten.Input View)

/-- Compute opens with an idle gap of 120 columns, so the first real order is later than
any skew along a road. -/
theorem early_blank (setup aux : ℕ) (fee : calendarFee setup ≤ s.plan.R)
    (young : v.center.head.age < s.compute + 120*s.Q) :
    (⟨s,v.center.head.addr,setup⟩ : Visit).issue aux v.center.head v.center.old.votes.order = Live.blank := by
  have r : 6*(⟨s,v.center.head.addr,setup⟩ : Visit).legalPeriod +
      5*(⟨s,v.center.head.addr,setup⟩ : Visit).code + 6*s.Q ≤ Eval.unit s :=
    ((⟨s,v.center.head.addr,setup⟩ : Visit).phase fee).1
  have g : 120*s.Q ≤ Eval.unit s := by
    unfold Visit.legalPeriod Visit.gap at r
    dsimp only at r
    omega
  have w : 4*Eval.unit s ≤ Eval.span s := by unfold Eval.unit; omega
  have z : Eval.span s ≤ s.compute := Nat.div_le_self _ _
  have pr : s.process = s.compute+s.compute := rfl
  have q := (stages s).1
  have f : ¬s.process ≤ v.center.head.age := by omega
  unfold Visit.issue
  rw [ite_eq_right (fun h => f h.1)]
  split
  swap
  · rfl
  unfold Visit.compute
  by_cases on : s.compute ≤ v.center.head.age
  swap
  · have c : (Live.clock s v.center.head.age).computing = false := decide_eq_false (by omega)
    simp [c]
  have less : v.center.head.age - s.compute < Eval.span s := by omega
  have round : (Live.clock s v.center.head.age).round = 0 := Nat.div_eq_of_lt less
  have tick : (Live.clock s v.center.head.age).tick = v.center.head.age - s.compute := Nat.mod_eq_of_lt less
  have unit : (Live.clock s v.center.head.age).unit = Eval.unit s := rfl
  rw [round,tick,unit]
  split
  · rfl
  rw [ite_eq_left (by omega),ite_eq_left rfl]
  unfold Visit.flags
  dsimp only
  have small : v.center.head.age - s.compute < (⟨s,v.center.head.addr,setup⟩ : Visit).gap := by
    unfold Visit.gap; dsimp only; omega
  have below : v.center.head.age - s.compute < (⟨s,v.center.head.addr,setup⟩ : Visit).gap +
      (⟨s,v.center.head.addr,setup⟩ : Visit).code := by omega
  rw [Nat.div_eq_of_lt below,Nat.mod_eq_of_lt below,ite_eq_right (by decide),ite_eq_left small]

/-- Up to the end of that gap a free narrow bit follows the staged orders and nothing else. -/
theorem early_copy (run : Need → Rows) (cfg : Live.Config) (mode : cfg.mode = .guarded)
    (fee : calendarFee cfg.setup ≤ s.plan.R) (young : v.center.head.age < s.compute + 120*s.Q) (adv same : Bool) (q : ℕ)
    (free : q < 4 ∨ (8 ≤ q ∧ q < 10) ∨ 19 ≤ q) :
    (issueWith run s cfg v false adv same).mail.narrow q =
      Live.Caller.copyLane v (Deck23.stage s v) q := by
  have r : 6*(⟨s,0,cfg.setup⟩ : Visit).legalPeriod + 5*(⟨s,0,cfg.setup⟩ : Visit).code + 6*s.Q ≤
      Eval.unit s := ((⟨s,0,cfg.setup⟩ : Visit).phase fee).1
  have lo : v.center.head.age + 1 < s.process := by
    have w : 4*Eval.unit s ≤ Eval.span s := by unfold Eval.unit; omega
    have z : Eval.span s ≤ s.compute := Nat.div_le_self _ _
    have pr : s.process = s.compute+s.compute := rfl
    have q := (stages s).1
    unfold Visit.legalPeriod Visit.gap at r
    dsimp only at r
    omega
  have c : (Live.clock s v.center.head.age).closing = false := by
    change decide (v.center.head.age+1 = s.process) = false
    exact decide_eq_false (by omega)
  rw [Deck23.issue_other (free:=free)]
  dsimp only [rawIssue]
  simp only [Live.Protection.before (Nat.lt_of_succ_lt lo)]
  rw [early_blank v _ _ fee young,mode]
  simp [Live.hold,c,Live.blank,carrying,Live.Caller.copyLane,narrowRow,
    show (Reading.guarded == Reading.guarded) = true from rfl]

/-- A letter in a neighbour's rack proves the neighbour is shown. -/
def Lit (v : Ten.Input View) : Prop :=
  ∀ d k l f z, (v.side d).old.rack k l f = some z → (v.side d).head.live = true

theorem move_seen (lit : Lit v) {g : Pace23.Layout} {k l : Bool} {a : Stamp} {q : ℕ}
    (h : (Pace23.step g (ports v View.card) k l).edit .util = .move a q) :
    (v.side (!k)).head.live = true := by
  have key : ∀ w, Pace23.advance g (ports v View.card) k l = w → w.data = .move a q →
      (v.side (!k)).head.live = true := by
    intro w h z
    unfold Pace23.advance at h
    dsimp only at h
    cases hp : Pace23.port g (ports v View.card) k l true with
    | none => simp only [hp] at h; split at h <;> subst h <;> cases z
    | some lp =>
      simp only [hp,Option.bind_some] at h
      cases hz : ((ports v View.card).side (!k)).mail k lp .newborn with
      | none => simp only [hz] at h; split at h <;> subst h <;> cases z
      | some y => exact lit _ _ _ _ y hz
  unfold Pace23.step at h
  dsimp only at h
  split at h
  · exact key _ rfl h
  cases h

/-- A utility rail that follows the staged orders carries the relay's command. -/
theorem link_of_copy (run : Need → Rows) (cfg : Live.Config) (lit : Lit v) (adv same k l b : Bool)
    (copy : (issueWith run s cfg v false adv same).mail.narrow (Slot.box (Slot.link k l false) b) =
      Live.Caller.copyLane v (Deck23.stage s v) (Slot.box (Slot.link k l false) b)) :
    (issueWith run s cfg v false adv same).mail.narrow (Slot.box (Slot.link k l false) b) =
      Relay23.value k v.center.old.narrow (v.side (!k)).old.narrow (v.side k).old.narrow
        ((Pace23.step (Pace23.atLevel s) (wipeView (ports v View.card)) k l).write k l {})
        (Slot.box (Slot.link k l false) b) := by
  rw [copy,step_wipe]
  have code_ : Mail.code (Deck23.stage s v) (Slot.link k l false) b =
      codeOf ((Pace23.step (Pace23.atLevel s) (ports v View.card) k l).edit .util) k false b :=
    (stage_link s v k l false b).trans (lane_code s _ k l false b)
  have code' : Mail.code ((Pace23.step (Pace23.atLevel s) (ports v View.card) k l).write k l {})
      (Slot.link k l false) b =
      codeOf ((Pace23.step (Pace23.atLevel s) (ports v View.card) k l).edit .util) k false b :=
    lane_code s _ k l false b
  have stored : Ribbon.stored (Slot.box (Slot.link k l false) b) = true := by
    cases k <;> cases l <;> cases b <;> decide
  have shared : sharedSlot (Slot.box (Slot.link k l false) b) = true := by
    cases k <;> cases l <;> cases b <;> decide
  generalize he : (Pace23.step (Pace23.atLevel s) (ports v View.card) k l).edit .util = e at code_ code'
  have g := congrArg Prod.fst code'
  have z := congrArg Prod.snd code'
  have g₀ := congrArg Prod.fst code_
  have z₀ := congrArg Prod.snd code_
  unfold Relay23.value Live.Caller.copyLane weave
  cases e with
  | keep =>
    simp only [Mail.code,codeOf,idle] at g z g₀ z₀
    simp [g,z,g₀,z₀,visible,Live.merge,Live.mirror,stored,shared,actBit,screen]
  | clear =>
    simp only [Mail.code,codeOf] at g z g₀ z₀
    simp [g,z,g₀,z₀,visible,Live.merge,Live.mirror,stored,shared,actBit,screen]
  | post a =>
    simp only [Mail.code,codeOf,Mail.read] at g z g₀ z₀
    simp [g,z,g₀,z₀,visible,Live.merge,Live.mirror,stored,shared,actBit,screen,copyShown,absent]
    cases b <;> rfl
  | move a q =>
    have on := move_seen v lit he
    obtain ⟨e,-,rfl⟩ := edit_src (pay:=false) he
    simp only [Mail.code,codeOf,Mail.read] at g z g₀ z₀
    have ne : ((!k) == k) = false := by cases k <;> rfl
    have fl : Option.filter (fun p : Bool × ℕ => (v.side p.1).head.live)
        (some (!k,Slot.box (Slot.link k e false) b)) = some (!k,Slot.box (Slot.link k e false) b) := by
      rw [Option.filter_some,ite_eq_left on]
    simp only [g,g₀,visible,Live.merge,Live.mirror,stored,shared,ne,fl,ite_true,Bool.not_true,
      Bool.false_eq_true,ite_false]
    cases k <;> cases e <;> cases b <;> rfl

/-- The utility rail of each lane after one early call is the relay's command. -/
theorem link_step (run : Need → Rows) (cfg : Live.Config) (mode : cfg.mode = .guarded)
    (fee : calendarFee cfg.setup ≤ s.plan.R) (young : v.center.head.age < s.compute + 120*s.Q) (lit : Lit v) (adv same k l b : Bool) :
    (issueWith run s cfg v false adv same).mail.narrow (Slot.box (Slot.link k l false) b) =
      Relay23.value k v.center.old.narrow (v.side (!k)).old.narrow (v.side k).old.narrow
        ((Pace23.step (Pace23.atLevel s) (wipeView (ports v View.card)) k l).write k l {})
        (Slot.box (Slot.link k l false) b) :=
  link_of_copy v run cfg lit adv same k l b
    (early_copy v run cfg mode fee young adv same _ (by cases k <;> cases l <;> cases b <;> decide))

#print axioms link_step
end
end Gacs.Paper.Uniform.Live.Desk.Wave.Line23
