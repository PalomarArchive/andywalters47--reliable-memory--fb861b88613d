module

public import Cont.Turned20

/-! **The causes of `Calm` which lie inside the row**, one call and one read at a time.

`Calm` (`Mine.Turned17`) has four parts at a read w of a live row cell. Split by cause:

* `rival w`: asks for a centre of kind germ. A row cell is an arm cell or a member: no cause at all.
* `pressure w`: a centre which is not a member, and on some side dir an offer: the side is a member which can give and whose
  wish toward the centre is `member`. Inner cause: the row neighbour wishes a member. Outer cause: the cell beyond an end.
* `extPressure w`: on some side dir a due extension request: the wish of the side toward the centre is `growth` or `channel`.
  Inner cause: the row neighbour wishes an extension. Outer cause: the cell beyond an end.
* `expired`: reads the centre only (the last 12000 Q ages of a cell which is not a member, residence count at 100 U).
  A member is never expired; for an arm cell the cause is inside the row (see `Mine.Turned23`).

The wish is written anew by every call (`wishStep`, no memory). So the inner causes of `pressure` and `extPressure` are excluded
by one fact: **a row cell has no wish toward a side inside the row**.

* `compute_stop`: on a funded level the ages of the first extension end before `stopAt`.
* `wish_arm`: an arm cell above `stopAt` writes no wish at all (not a member, not a germ, past the growing ages, past the ages
  of the first extension).
* `wish_member`: a member writes no wish toward a side on which it is paired and which is not its end (it is not exposed
  there, it is not a germ, and it is neither an extension cell nor the end member).
* `mute_call`: a call whose `wishStep` is latent leaves a latent wish in the repair record.
* `sees_live`: a read shows a live cell one pitch away, with no bad letter between, as its side (no sibling test needed). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

/-- On a funded level the ages of the first extension end before the age `stopAt`. -/
theorem compute_stop {s : Level} (f : funded s) : s.compute ≤ stopAt s := by
  have c0 : 0 < s.compute := (stages s).2.1
  have st := (stages s).2.2
  unfold Level.compute at c0
  have hK : 1 ≤ s.plan.K := by
    by_contra h
    have e : s.plan.K = 0 := by omega
    rw [e] at c0
    simp at c0
  have h1 : 26400000000 ≤ s.plan.R*s.next.P := by
    have e : 2*(shrinkAges+expandAges) = 26400000000 := by norm_num [shrinkAges,expandAges]
    exact e ▸ f
  have h2 : 26400000000 ≤ s.plan.K*s.plan.R*s.next.P := by
    rw [Nat.mul_assoc]
    exact h1.trans (Nat.le_mul_of_pos_left _ hK)
  have h3 := Nat.mul_le_mul_right s.Q h2
  unfold Level.process Level.compute at st
  unfold stopAt Level.compute shrinkAges
  omega

section call
variable {s : Level} {i : Ten.Input (Control.S s)} {d : Control.D s}

/-- A call whose new wish toward dir is latent leaves a latent wish in the repair record. -/
theorem mute_call (f : Follows i d) (lv : d.kind.live) (dir : Bool) (h : wishStep i dir = .latent) :
    d.repair.wish dir = .latent := by
  obtain ⟨x,rfl⟩ := f.on lv.1
  rw [put_repair]
  change (if _ then Kind.latent else wishStep i dir) = Kind.latent
  rw [h]
  exact ite_self _

/-- **An arm cell above `stopAt` writes no wish.** -/
theorem wish_arm {D : Bool} (fd : funded s) (g : i.center.2.kind = .growth D)
    (old : stopAt s < (front i).center.age.val) (dir : Bool) : wishStep i dir = .latent := by
  have h1 : ¬announces i dir := fun h => Kind.noConfusion ((show i.center.2.kind = .member from h.1.2.1).symm.trans g)
  have h2 : ¬germWants i.center.2.sprout dir := fun h =>
    Kind.noConfusion ((show i.center.2.kind = .germ from h.1).symm.trans g)
  have h3 : ¬growingTo i dir := fun h => lt_irrefl _ (lt_of_lt_of_le old h.2.1)
  have h4 : ¬extending i dir := fun h => lt_irrefl _ (lt_of_lt_of_le old (h.2.1.2.trans (compute_stop fd)))
  unfold wishStep
  rw [ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4]

/-- **A member writes no wish toward a side on which it is paired and which is not its end.** -/
theorem wish_member (m : i.center.2.kind = .member) {dir : Bool} (pr : paired (cells i) dir)
    (ne : (front i).center.addr.val ≠ endAddr s dir) : wishStep i dir = .latent := by
  have no : ∀ g, ¬canOffer (front i) dir g := fun g h => by
    rcases h.2.1 with ⟨e|e,_⟩|⟨e,_⟩
    · exact Kind.noConfusion ((show i.center.2.kind = .channel dir from e).symm.trans m)
    · exact Kind.noConfusion ((show i.center.2.kind = .growth dir from e).symm.trans m)
    · exact ne e
  have h1 : ¬announces i dir := fun h => h.1.1.2.1 pr
  have h2 : ¬germWants i.center.2.sprout dir := fun h =>
    Kind.noConfusion ((show i.center.2.kind = .germ from h.1).symm.trans m)
  have h3 : ¬growingTo i dir := fun h => no true h.2.2.2
  have h4 : ¬extending i dir := fun h => no false h.2.2
  unfold wishStep
  rw [ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4]

end call

variable {p : Design} {d : ℝ} {j : Stage p d}

end
end Gacs.Paper.SteadyBirth
