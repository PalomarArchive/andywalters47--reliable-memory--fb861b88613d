module

public import Gacs.Paper.Uniform.LiveEffects23

/-! The second pair of a lane always follows the first: same kind of order, same lane read.
So the utility rail can stand in for the second plane of the relay, and nothing has to be
known about the wide rows. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.Line23
open Twelve Seventeen Template Access Mail
open scoped Classical Template.Eval
noncomputable section
set_option maxHeartbeats 400000

variable {g : Pace23.Layout} {i : Ten.Input Card} {k l : Bool}

theorem twins (g : Pace23.Layout) (i : Ten.Input Card) (k l : Bool) :
    let c := Pace23.step g i k l
    (c.edit .util = .keep ∧ c.edit .pay = .keep) ∨ (c.edit .util = .clear ∧ c.edit .pay = .clear) ∨
    (∃ a b, c.edit .util = .post a ∧ c.edit .pay = .post b) ∨
    ∃ a b e, Pace23.port g i k l true = some e ∧ c.edit .util = .move a (Slot.link k e false) ∧
      c.edit .pay = .move b (Slot.link k e true) := by
  dsimp only
  have key : ∀ w, Pace23.advance g i k l = w → (w.data = .clear ∧ w.pay = .clear) ∨
      (∃ a b, w.data = .post a ∧ w.pay = .post b) ∨
      ∃ a b e, Pace23.port g i k l true = some e ∧ w.data = .move a (Slot.link k e false) ∧
        w.pay = .move b (Slot.link k e true) := by
    intro w h
    unfold Pace23.advance at h
    dsimp only at h
    cases hp : Pace23.port g i k l true with
    | none =>
      simp only [hp] at h
      split at h <;> subst h
      · exact .inr (.inl ⟨_,_,rfl,rfl⟩)
      exact .inl ⟨rfl,rfl⟩
    | some lp =>
      simp only [hp,Option.bind_some] at h
      cases hz : (i.side (!k)).mail k lp .newborn with
      | none =>
        simp only [hz] at h
        split at h <;> subst h
        · exact .inr (.inl ⟨_,_,rfl,rfl⟩)
        exact .inl ⟨rfl,rfl⟩
      | some y =>
        simp only [hz] at h
        split at h
        · subst h; exact .inr (.inl ⟨_,_,rfl,rfl⟩)
        split at h
        · split at h <;> subst h
          · exact .inr (.inr ⟨_,_,lp,rfl,rfl,rfl⟩)
          exact .inl ⟨rfl,rfl⟩
        subst h; exact .inl ⟨rfl,rfl⟩
  unfold Pace23.step
  dsimp only
  split
  · exact .inr (key _ rfl)
  exact .inl ⟨rfl,rfl⟩

/-- Read the first pair at the addresses of the second. -/
def twin (x : Thread) : Thread := fun q =>
  if 64 ≤ q ∧ q < 80 then x (q-2)
  else if 22 ≤ q ∧ q < 26 then x (2+q%2)
  else if 30 ≤ q ∧ q < 34 then x (q-26) else x q

theorem twin_link (x : Thread) (k l b : Bool) :
    twin x (Slot.box (Slot.link k l true) b) = x (Slot.box (Slot.link k l false) b) := by
  cases k <;> cases l <;> cases b <;> rfl
theorem twin_origin (x : Thread) (k b : Bool) :
    twin x (Slot.box (Slot.display k) b) = x (Slot.box Slot.util b) := by
  cases k <;> cases b <;> rfl
theorem twin_tap (x : Thread) (k b : Bool) :
    twin x (Slot.box (Slot.received k) b) = x (Slot.box (Slot.retrieved k) b) := by
  cases k <;> cases b <;> rfl

/-- The command for a link place, spelled out by the kind of the edit. -/
def told (k : Bool) (self prev : Thread) (pay b : Bool) (l : Bool) : Mutation → Bool
  | .keep => self (Slot.box (Slot.link k l pay) b)
  | .clear => false
  | .post _ => self (Slot.box (if pay then Slot.display k else Slot.util) b)
  | .move _ q => prev (Slot.box q b)

theorem command_told (s : Level) (i : Ten.Input Card) (k l pay b : Bool) (self prev next : Thread) :
    Relay23.value k self prev next ((Pace23.step (Pace23.atLevel s) i k l).write k l {})
      (Slot.box (Slot.link k l pay) b) =
    told k self prev pay b l ((Pace23.step (Pace23.atLevel s) i k l).edit (if pay then .pay else .util)) := by
  have c : Mail.code ((Pace23.step (Pace23.atLevel s) i k l).write k l {}) (Slot.link k l pay) b =
      codeOf ((Pace23.step (Pace23.atLevel s) i k l).edit (if pay then .pay else .util)) k pay b :=
    lane_code s i k l pay b
  generalize (Pace23.step (Pace23.atLevel s) i k l).edit (if pay then .pay else .util) = e at c ⊢
  have g := congrArg Prod.fst c
  have z := congrArg Prod.snd c
  unfold Relay23.value
  cases e with
  | keep => simp only [Mail.code,codeOf,idle] at g z; simp only [g,z]; rfl
  | clear => simp only [Mail.code,codeOf] at g z; simp only [g,z]; rfl
  | post a =>
    simp only [Mail.code,codeOf,Mail.read] at g z; simp only [g,z]
    cases pay <;> rfl
  | move a q =>
    simp only [Mail.code,codeOf,Mail.read] at g z
    have ne : ((!k) == k) = false := by cases k <;> rfl
    simp only [g,ne]; rfl

/-- Only a lane that really has a rear port reads its rear neighbour, and none reads ahead. -/
theorem command_local (s : Level) (i : Ten.Input Card) (k l b : Bool)
    (self prev prev' next next' : Thread)
    (same : ∀ e, Pace23.port (Pace23.atLevel s) i k l true = some e → prev = prev') :
    Relay23.value k self prev next ((Pace23.step (Pace23.atLevel s) i k l).write k l {})
      (Slot.box (Slot.link k l false) b) =
    Relay23.value k self prev' next' ((Pace23.step (Pace23.atLevel s) i k l).write k l {})
      (Slot.box (Slot.link k l false) b) := by
  rw [command_told s i k l false,command_told s i k l false]
  rcases twins (Pace23.atLevel s) i k l with ⟨e,-⟩|⟨e,-⟩|⟨a,c,e,-⟩|⟨a,c,q,p,e,-⟩ <;>
    simp only [Bool.false_eq_true,ite_false,e,told]
  rw [same q p]

/-- The mirrored second plane obeys the second half of the same command. -/
theorem command_twin (s : Level) (i : Ten.Input Card) (k l b : Bool) (self prev next : Thread) :
    Relay23.value k (twin self) (twin prev) (twin next)
      ((Pace23.step (Pace23.atLevel s) i k l).write k l {}) (Slot.box (Slot.link k l true) b) =
    Relay23.value k self prev next ((Pace23.step (Pace23.atLevel s) i k l).write k l {})
      (Slot.box (Slot.link k l false) b) := by
  rw [command_told s i k l true,command_told s i k l false]
  rcases twins (Pace23.atLevel s) i k l with ⟨e,f⟩|⟨e,f⟩|⟨a,c,e,f⟩|⟨a,c,q,p,e,f⟩ <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,e,f,told]
  · exact twin_link _ _ _ _
  · exact twin_origin _ _ _
  exact twin_link _ _ _ _

#print axioms command_local
#print axioms command_twin
end
end Gacs.Paper.Uniform.Live.Desk.Wave.Line23
