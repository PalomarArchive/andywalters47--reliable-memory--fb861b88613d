module

public import Gacs.Paper.Uniform.LiveSame23
public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveCallerDeadline

/-! §19.11. During the actual final tally and subsequent active suffix no other data movement writes the selected narrow Hold rail. The one-call statement `executes` holds outside the protection window. This statement concerns one site and its actual old order, with arbitrary neighbor contents. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Caller
open Twelve Thirteen Seventeen Template Systematic
open scoped Classical Template.Eval Control
noncomputable section
variable {s : Level} {p : Access.Plan} {i : Ten.Input View}


open Twenty Parity.Scalar Systematic.ReadBack
variable {v : Visit} {n : ℕ}

def selected (s : Level) (cfg : Live.Config) (i : Ten.Input View) :=
  (⟨s,i.center.head.addr,cfg.setup⟩ : Visit).issue cfg.upperUtility i.center.head
    i.center.old.votes.order

theorem executes (cfg : Live.Config) (run : Need → Rows) (advance : Bool)
    (mode : cfg.mode = .guarded) (member : i.center.head.member = true)
    (late : s.process ≤ i.center.head.age)
    (out : ¬(Protection.begin (⟨s,i.center.head.addr,cfg.setup⟩ : Visit) ≤ i.center.head.age ∧
      i.center.head.age < Protection.endAt (⟨s,i.center.head.addr,cfg.setup⟩ : Visit)))
    (b : Bool) {f : Thread → Bool}
    (task : Does (selected s cfg i) b f) :
    (issueWith run s cfg i false advance).mail.narrow (Slot.box Slot.hold b) =
      f i.center.old.narrow := by
  let o := Gacs.Paper.Uniform.Live.Deck23.lanesOf s (ports i View.card) {}
  have hit := task.2 advance s i o (fun j => (i.side j).head.live)
    (Gacs.Paper.Uniform.Live.Deck23.spared _ _ _ _ (by decide))
  have closed : (clock s i.center.head.age).closing = false := decide_eq_false (by omega)
  have day : s.compute ≤ i.center.head.age := by have := stages s; omega
  have k := task.1
  unfold selected at k hit
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_late _ _ _ _ _ _ _ day]
  dsimp only [rawIssue,Proc.run,Proc.base,o] at hit ⊢
  simp only [member,mode,show (Reading.guarded == Reading.guarded) = true from rfl,ite_true,Bool.false_and,hold,closed,Bool.false_eq_true,ite_false,k,
    Gacs.Paper.Uniform.Live.Deck23.stage_late _ _ day,Protection.outside out] at hit ⊢
  exact hit

def outcome (old : Memory) (b : Bool) :=
  if old.votes.order%4 = 1 then old.narrow (Slot.box Slot.hold b)
  else choice b old.narrow

def Tally (s : Level) (d : Control.D s) (old : Memory) (new : Thread) :=
  d.kind = .member → d.core.val.age.val < s.growing →
  (d.core.val.age.val + 1 = due s → ∀ b,
    new (Slot.box Slot.hold b) = outcome old b) ∧
  (due s ≤ d.core.val.age.val → ∀ b,
    new (Slot.box Slot.hold b) = old.narrow (Slot.box Slot.hold b))

variable {k : ℕ} (cfg : Live.Config) (run : Need → Rows) (i : Ten.Input (Live.Cell s k))

theorem emitted (mode : cfg.mode = .guarded) (setup : cfg.setup = 305)
    {new : Thread} (back : ∀ j < Ribbon.count, new j = (switchWith run cfg i).effect.mail.narrow j) :
    Tally s i.center.raw.2 i.center.scalar new := by
  intro live limit
  let v : Visit := ⟨s,(looks i).center.head.addr,cfg.setup⟩
  have num : turn v = due s := by unfold v; rw [setup]; rfl
  have member : (looks i).center.head.member = true := decide_eq_true live
  have germ : (looks i).center.head.germ = false :=
    decide_eq_false (show i.center.raw.2.kind ≠ .germ by rw [live]; decide)
  have f := no cfg run i (.inl (by have := stages s;omega))
  have age : (looks i).center.head.age = i.center.raw.2.core.val.age.val := rfl
  have q := (stages s).1
  have a : s.process+s.Q ≤ due s := num ▸ begin v
  have wide : ∀ {n : ℕ}, due s ≤ n+1 → ¬(Protection.begin v ≤ n ∧ n < Protection.endAt v) := by
    intro n e
    rw [← num] at e
    unfold turn resumeAt commitAt endPass at e
    unfold Protection.endAt Protection.begin Protection.cut
    have q₀ := (stages s).1
    have e₁ : v.s.Q = s.Q := rfl
    have e₂ : v.s.process = s.process := rfl
    omega
  constructor
  · intro last b
    rw [back _ (by cases b <;> decide),reply,f]
    by_cases ok : i.center.scalar.votes.order%4 = 1
    · rw [outcome,ite_eq_left ok]
      exact executes cfg run _ mode member (by omega) (wide (by omega)) b
        (wiping v member germ limit (last.trans num.symm) ok b)
    rw [outcome,ite_eq_right ok]
    exact executes cfg run _ mode member (by omega) (wide (by omega)) b
      (resultAt v member germ limit (last.trans num.symm) ok b)
  intro later b
  rw [back _ (by cases b <;> decide),reply,f]
  exact executes cfg run _ mode member (by omega) (wide (by omega)) b
    (remainsAt v member germ limit (num.le.trans later) b)


end
end Gacs.Paper.Uniform.Live.Caller

