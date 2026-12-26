module

public import Gacs.Paper.Uniform.LiveActive
public import Gacs.Paper.Uniform.LiveReturn

/-! I → F. The two physical branch tests use exactly the
existing ending guard, masked old kind, actually chosen
edit and the age after that edit. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Access
open Twelve Template
open scoped Classical Control Template.Eval
noncomputable section

def cut (x : Sample) := decide (Control.ending x.seen ∧
  (Template.next x).kind = .member ∧ (Template.next x).core.val.age.val = 0)

def adv (x : Sample) :=
  let d := Control.step x.s (ports (input x) Cell.raw)
  decide (d.kind ≠ .vac ∧ d.core.val.age.val ≠
    (Control.masked (ports (input x) Cell.raw)).center.2.core.val.age.val)

/-- The caller's word: the cell stays occupied and keeps its address. -/
def same (x : Sample) : Bool :=
  decide ((Template.next x).kind ≠ .vac ∧
    (Template.next x).core.val.addr.val = x.seen.center.2.core.val.addr.val)

theorem adv_eq (x : Sample) :
    adv x = decide ((Template.next x).kind ≠ .vac ∧
      (Template.next x).core.val.age.val ≠ x.seen.center.2.core.val.age.val) := by
  rw [adv,old];rfl

def current (x : Sample) := (looks (input x)).center

theorem reply (p : Plan) (x : Sample) :
    (p.call x).effect = issueWith p.codec x.s (p.cfg x.s) (looks (input x)) (cut x) (adv x) (same x) := by
  unfold Plan.call switchWith
  simp only [old,adv_eq]
  rfl

theorem seen (x : Sample) : x.blur.seen = x.seen := by
  simp only [Sample.seen,Sample.blur,Sample.old,Control.masked_eq,
    Frontier.Upper.sensed,Frontier.Upper.ports,Twenty.ports_twice]

theorem adv_iff (x : Sample) :
    (¬(Template.edit x).kind = .vac) ∧
      ¬(Template.edit x).core.val.age.val = x.seen.center.2.core.val.age.val ↔
    (Template.next x.blur).kind ≠ .vac ∧
      (Template.next x.blur).core.val.age.val ≠ x.blur.seen.center.2.core.val.age.val := by
  rw [next_blur,seen x]
  change _ ↔ (Template.next x).kind ≠ .vac ∧
    (Template.next x).core.val.age.val ≠ x.seen.center.2.core.val.age.val
  rw [next_kind]
  by_cases t : (Template.edit x).kind = .vac
  · simp [t]
  change _ ↔ _ ∧ (Control.commit x.seen (Template.edit x)).core.val.age.val ≠ _
  rw [Control.commit,ite_eq_right t]
  rfl

def advanceCode : Bit 160 (fun x => adv x.blur) :=
  (Bit.ofGate ((Gate.and (Gate.neg (Rank.eq chosenHead.kind (Rank.pure .vac))).widen
    (Gate.neg (Num.eq chosenHead.age (headIn none).age.widen)).widen).rewrite adv_iff)).rename
      (by intro x; dsimp only; rw [adv_eq])

theorem same_iff (x : Sample) :
    ((¬(Template.edit x).kind = .vac) ∧ (Template.edit x).core.val.addr.val = x.seen.center.2.core.val.addr.val) ↔
    (Template.next x.blur).kind ≠ .vac ∧
      (Template.next x.blur).core.val.addr.val = x.blur.seen.center.2.core.val.addr.val := by
  rw [next_blur,seen x]
  change _ ↔ (Template.next x).kind ≠ .vac ∧ _
  rw [next_kind]
  by_cases t : (Template.edit x).kind = .vac
  · simp [t]
  change _ ↔ _ ∧ (Control.commit x.seen (Template.edit x)).core.val.addr.val = _
  rw [Control.commit,ite_eq_right t]
  rfl

def sameF (m : ℕ) : Flag m 160 same :=
  Form.use ((Bit.ofGate ((Gate.and (Gate.neg (Rank.eq chosenHead.kind (Rank.pure .vac))).widen
    (Signed.eq chosenHead.addr (headIn none).addr.widen).widen).rewrite same_iff)).rename
      (by intro x; rfl))

def advanced (m : ℕ) : Flag m 160 adv := Form.use advanceCode

theorem cut_iff (x : Sample) :
    Control.ending x.seen ∧ (Template.edit x).kind = .member ∧
      (Template.edit x).core.val.age.val = 0 ↔
    Control.ending x.blur.seen ∧ (Template.next x.blur).kind = .member ∧
      (Template.next x.blur).core.val.age.val = 0 := by
  rw [next_blur,seen x]
  change _ ↔ Control.ending x.seen ∧ (Template.next x).kind = .member ∧
    (Template.next x).core.val.age.val = 0
  rw [next_kind]
  by_cases t : (Template.edit x).kind = .member
  · have u : (Template.edit x).kind ≠ .vac := by rw [t]; decide
    change _ ↔ _ ∧ _ ∧ (Control.commit x.seen (Template.edit x)).core.val.age.val = 0
    rw [Control.commit,ite_eq_right u]
    rfl
  simp only [t,false_and]

def endingCode : Bit 156 (fun x => cut x.blur) :=
  Bit.ofGate ((Gate.and ending.widen
    (Gate.and (Rank.eq chosenHead.kind (Rank.pure .member))
      (Num.eq chosenHead.age (Num.lit 0)))).rewrite cut_iff)

def crossed (m : ℕ) : Flag m 156 cut := Form.use endingCode

def mode (m : ℕ) :
    Flag m 68 (fun x => updateBranch x.s (current x).head) :=
  Form.use (Bit.and (Bit.ofGate ((atKind none .germ).widen (k := 67)))
    (Bit.ofGate (Template.inside none)))

def member (m : ℕ) :
    Flag m 66 (fun x => (current x).head.member) :=
  Form.use (Bit.ofGate (atKind none .member))

def ran (m : ℕ) : Flag m 1 (fun x => (current x).rand) := Form.use entropy

theorem center (x : Sample) : (current x).old = memory .center x := rfl

end
end Gacs.Paper.Uniform.Live.Access
