module

public import Gacs.Paper.Uniform.LiveTwin23
public import Gacs.Paper.Uniform.LiveTaps23

/-! What one call does to the listening side of an open receiver, for any three cards.
The pair, its mark, and the mirrored second pair all follow the lane's own tap. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.Line23
open Twelve Seventeen Template Access Mail
open scoped Classical Template.Eval
noncomputable section
set_option maxHeartbeats 400000

variable {s : Level}

/-- The lane command at a listening place, spelled out by the tap. -/
theorem value_tap (i : Ten.Input Card) (k pay b : Bool) (self prev next : Thread) :
    Relay23.value k self prev next ((Pace23.step (Pace23.atLevel s) i k true).write k true {})
      (Slot.box (bay (!k) pay) b) =
    match (Pace23.step (Pace23.atLevel s) i k true).tap with
    | none => self (Slot.box (bay (!k) pay) b)
    | some w => match (if pay then w.pay else w.data) with
      | .move _ src => prev (Slot.box src b)
      | .clear => false
      | _ => self (Slot.box (bay (!k) pay) b) := by
  have t : Mail.code ((Pace23.step (Pace23.atLevel s) i k true).write k true {}) (bay (!k) pay) b =
      match (Pace23.step (Pace23.atLevel s) i k true).tap with
      | none => Mail.idle
      | some w => match (if pay then w.pay else w.data) with
        | .move _ src => Mail.read (some (!k)) (Slot.box src b)
        | .clear => (none,.fill false)
        | _ => Mail.idle := tap_bay s i k pay b
  have ne : ((!k) == k) = false := by cases k <;> rfl
  unfold Relay23.value
  cases e : (Pace23.step (Pace23.atLevel s) i k true).tap with
  | none =>
    rw [e] at t
    have g := congrArg Prod.fst t
    have z := congrArg Prod.snd t
    simp only [Mail.code,idle] at g z
    simp only [g,z]; rfl
  | some q =>
    rw [e] at t
    dsimp only at t ⊢
    cases r : (if pay then q.pay else q.data) <;> rw [r] at t <;>
      have g := congrArg Prod.fst t <;> have z := congrArg Prod.snd t <;>
      simp only [Mail.code,Mail.read,idle] at g z <;> simp only [g,z,ne] <;> rfl

/-- The mirrored second pair at a listening place follows the first. -/
theorem value_twin (i : Ten.Input Card) (k b : Bool) (self prev next : Thread) :
    Relay23.value k (twin self) (twin prev) (twin next)
      ((Pace23.step (Pace23.atLevel s) i k true).write k true {}) (Slot.box (bay (!k) true) b) =
    Relay23.value k self prev next ((Pace23.step (Pace23.atLevel s) i k true).write k true {})
      (Slot.box (bay (!k) false) b) := by
  rw [value_tap,value_tap]
  cases e : (Pace23.step (Pace23.atLevel s) i k true).tap with
  | none => exact twin_tap _ _ _
  | some w =>
    rcases land_kind e with ⟨x,y,l,-,p,q⟩|⟨p,q⟩ <;> simp only [Bool.false_eq_true,ite_true,ite_false,p,q]
    exact twin_link _ _ _ _

/-- A listening place reads its rear neighbour only through a real port. -/
theorem value_local (i : Ten.Input Card) (k b : Bool) (self prev prev' next next' : Thread)
    (same : ∀ e, Pace23.port (Pace23.atLevel s) i k true true = some e → prev = prev') :
    Relay23.value k self prev next ((Pace23.step (Pace23.atLevel s) i k true).write k true {})
      (Slot.box (bay (!k) false) b) =
    Relay23.value k self prev' next' ((Pace23.step (Pace23.atLevel s) i k true).write k true {})
      (Slot.box (bay (!k) false) b) := by
  rw [value_tap,value_tap]
  cases e : (Pace23.step (Pace23.atLevel s) i k true).tap with
  | none => rfl
  | some w =>
    rcases land_kind e with ⟨x,y,l,z,p,-⟩|⟨p,-⟩ <;> simp only [Bool.false_eq_true,ite_false,p]
    rw [same l z]

/-- An open receiver that listens and hears its lane stores what the lane taps. -/
theorem listens (v : Ten.Input View) (addr age : ℕ) (k : Bool) (m raw : Memory) (next : Thread) (old : Letter)
    (h : m = Seal23.select s.Q (Seal23.spacing s) addr age v (Deck23.tap s v (Deck23.heard v)) raw)
    (rec : v.center.old.latch.receiving = true) (no : Seal23.resetting s age = false)
    (yes : Seal23.listening s age = true) (lit : Deck23.heard v (!k) = true) :
    (∀ b, m.narrow (Slot.box (bay (!k) false) b) =
      Relay23.value k v.center.old.narrow (v.side (!k)).old.narrow next
        ((Pace23.step (Pace23.atLevel s) (ports v View.card) k true).write k true {})
        (Slot.box (bay (!k) false) b)) ∧
    (m.latch.port (!k)).adj = match (Pace23.step (Pace23.atLevel s) (ports v View.card) k true).tap with
      | none => (v.center.old.latch.port (!k)).adj
      | some w => (w.data.replace old).any Stamp.adj := by
  have pair : Seal23.localPair m (!k) = Seal23.receive v.center.old (Seal23.resetting s age)
      (Seal23.listening s age) (Deck23.tap s v (Deck23.heard v)) (!k) := by
    subst h; cases k <;> rfl
  rw [no,yes] at pair
  unfold Seal23.receive Deck23.tap at pair
  dsimp only at pair
  rw [rec,lit] at pair
  simp only [Bool.not_true,Bool.false_eq_true,ite_false,ite_true] at pair
  have same : Deck23.call s v (!k) = Pace23.step (Pace23.atLevel s) (ports v View.card) k true := by
    unfold Deck23.call; rw [Bool.not_not]; rfl
  rw [same] at pair
  have lo := congrArg Seal23.Pair.lo pair
  have hi := congrArg Seal23.Pair.hi pair
  have adj := congrArg Seal23.Pair.adj pair
  refine ⟨fun b => ?_,?_⟩
  · rw [value_tap]
    cases e : (Pace23.step (Pace23.atLevel s) (ports v View.card) k true).tap with
    | none => rw [e] at lo hi; cases b <;> assumption
    | some w =>
      rw [e] at lo hi
      rcases land_kind e with ⟨x,y,l,-,p,-⟩|⟨p,-⟩ <;>
        simp only [Option.map_some,Option.getD_some,Deck23.carry,p,Bool.false_eq_true,ite_false] at lo hi ⊢ <;>
        cases b <;> assumption
  refine adj.trans ?_
  cases e : (Pace23.step (Pace23.atLevel s) (ports v View.card) k true).tap with
  | none => rfl
  | some w => rcases land_kind e with ⟨x,y,l,-,p,-⟩|⟨p,-⟩ <;> simp only [Option.map_some,Option.getD_some,p] <;> rfl

#print axioms value_twin
#print axioms value_local
#print axioms listens
end
end Gacs.Paper.Uniform.Live.Desk.Wave.Line23
