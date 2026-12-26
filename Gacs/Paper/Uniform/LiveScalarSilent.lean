module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveScalarPanel

/-! §19.11. On a call with no pending codec the ordinary physical movement and assignment alone determine each low or high Hold bit. The call must lie after the protection window. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Scalar
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n k j r : ℕ} {y : Wave.Triple s}

open Pulse Pulse.BusRun

def Does (q : Task) (b : Bool) (f : Thread → Bool) :=
  q.pending = none ∧ ∀ (a : Bool) (s : Level) (I : Ten.Input View) (o : Orders)
    (u : Bool → Bool), Mail.code o Slot.hold b = Mail.idle →
    Proc.run q a s I o u (Slot.box Slot.hold b) = f I.center.old.narrow

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (mode : p.mode = .guarded) (a : Wave.inside s.next i)
include h reads mode a

theorem addressing (lo : entry s.next i ≤ t) (hi : t < date s.next i s.next.growing)
    (late : Protection.endAt (visitAt p s i) ≤ Wave.count s.next i t)
    (b₀ : Bool) {f : Thread → Bool}
    (ctl : Does (issuedAt v y i (Wave.count s.next i t)) b₀ f) :
    Proc.word v d x i (t+1) (Slot.box Slot.hold b₀) = f (Proc.word v d x i t) := by
  have st := stages s.next
  have k := sides _ _ a
  have q : s.next.Q ≤ s.next.compute := Fabric.available _
  have top : t < 132*(s.next.U+s.next.process) := by unfold date at hi;omega
  have b := (h.sound t top ((warmEntry _ _).trans ((Nat.sub_le _ _).trans lo))).clock
  have age : s.next.process ≤ Wave.count s.next i t ∧ Wave.count s.next i t < s.next.growing := by
    rw [entry_date] at lo
    unfold date at lo hi
    unfold Wave.count;omega
  let z := (d.site v x t i).blur
  have localAge : (current z).head.age = Wave.count s.next i t :=
    (Seed.located b root a).2.trans (Nat.mod_eq_of_lt (by omega))
  have early : Access.cut z = false := by
    change Access.cut (d.site v x t i).blur = _
    rw [Access.cut,decide_eq_false_iff_not]
    intro bad
    have last : (current z).head.age = s.next.U-1 := bad.1.1
    omega
  have k₀ : z.s.process ≤ (current z).head.age := by rw [localAge];exact age.1
  have k₁ : z.s.compute ≤ (current z).head.age := by rw [localAge];change s.next.compute ≤ _;omega
  let j := Slot.box Slot.hold b₀
  have fit : j < Ribbon.count := by unfold j;cases b₀ <;> decide
  have read : Proc.word v d x i (t+1) j = (p.call z).effect.mail.narrow j :=
    (Seed.returned b x i reads.cost).narrow j fit
  have task₀ : Access.job p z = issuedAt v y i (Wave.count s.next i t) := h.job reads a lo hi
  have e : Warp.sibling (selectedRow (Access.job p z) p.codec)
      (selectedRow (Access.job p z) wires) j := by
    rw [task₀,selectedRow,selectedRow,ctl.1];exact ⟨rfl,rfl⟩
  have va : Access.visit p z = visitAt p s i :=
    congrArg (fun r => (⟨s.next,r,p.setup⟩ : Visit)) (Seed.located b root a).1
  have out : ¬(Protection.begin (Access.visit p z) ≤ (current z).head.age ∧
      (current z).head.age < Protection.endAt (Access.visit p z)) := by
    rw [va,localAge];omega
  rw [read,physical early k₀ out e,mode,Proc.baseOps z k₁,task₀]
  exact ctl.2 _ _ _ _ _ (Gacs.Paper.Uniform.Live.Deck23.spared _ _ Slot.hold b₀ (by decide))

omit h reads mode a in
theorem choose {u : Visit} {a w : ℕ} (c : Command u.s a w) (b : Bool) :
    Does (u.commit c) b (fun x => Live.majority (x (Slot.box 5 b))
       (x (Slot.box 6 b)) (x (Slot.box 7 b))) := by
  refine ⟨rfl,?_⟩
  intro advance s I o shown e
  let B (k : ℕ) := Slot.box k b
  have m : o.move (B 4) = none := (Prod.mk.inj e).1
  have h₀ : sharedSlot (B 4) = true := by cases b <;> decide
  have h₁ : Ribbon.stored (B 4) = true := by cases b <;> decide
  have h₂ : lines I.center (B 5) = I.center.old.narrow (B 5) := by cases b <;> rfl
  have h₃ : lines I.center (B 6) = I.center.old.narrow (B 6) := by cases b <;> rfl
  have h₄ : lines I.center (B 7) = I.center.old.narrow (B 7) := by cases b <;> rfl
  have op : ((u.commit c).assign o).action (B 4) =
      .vote (none,B 5) (none,B 6) (none,B 7) := by
    cases a : c.fromMail.isSome <;> cases b <;> simp only [Visit.commit,a,Bool.false_eq_true,↓reduceIte] <;> rfl
  have move : ((u.commit c).assign o).move (B 4) = none := by
    cases a : c.fromMail.isSome <;> simp only [Visit.commit,a,Bool.false_eq_true,↓reduceIte] <;> exact m
  change weave I (Live.visible (Live.merge (mirror ((u.commit c).assign o)) {}) shown)
    (B 4) = Live.majority (I.center.old.narrow (B 5)) (I.center.old.narrow (B 6)) (I.center.old.narrow (B 7))
  simp [weave,Live.visible,Live.merge,mirror,move,op,h₀,h₁,actBit,atSide,screen,absent,h₂,h₃,h₄]


end
end Gacs.Paper.Uniform.Live.Parity.Scalar
