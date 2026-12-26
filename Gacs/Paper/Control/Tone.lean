module

public import Gacs.Paper.Control.Step
public import Gacs.Paper.Control.ToneSet

/-! §21.4. **The control step does not read the color of a side which is not adjacent.** -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
section

variable {s : Level}

/-- Records with a color. -/
class Hued (X : Type) where
  hue : X → Bool
  dye : Bool → X → X

instance : Hued (Cell s) := ⟨fun x => x.color,fun c x => {x with color := c}⟩
instance : Hued (Actor s) := ⟨fun x => x.color,fun c x => {x with color := c}⟩
instance : Hued (Repair s) := ⟨fun x => x.color,fun c x => {x with color := c}⟩
instance : Hued (Sprout s) := ⟨fun x => x.color,fun c x => {x with color := c}⟩
instance : Hued (Marked s) := ⟨fun x => x.color,fun c x => {x with color := c}⟩

/-- The same record in the color c. -/
def tint (c : Bool) (d : D s) : D s := {d with core := ⟨{d.core.val with color := c},d.core.property⟩}
instance : Hued (D s) := ⟨fun x => x.core.val.color,tint⟩
instance : Hued (S s) := ⟨fun x => x.2.core.val.color,fun c x => (x.1,tint c x.2)⟩

theorem tint_self (d : D s) : tint d.core.val.color d = d := rfl
theorem tint_twice (a b : Bool) (d : D s) : tint a (tint b d) = tint a d := rfl

/-- Every side without contact is shown in the color c. -/
def shade {X : Type} [Hued X] (c : Bool) (u : Input X) : Input X :=
  ⟨u.center,fun j => Hued.dye (if u.adjacent j then Hued.hue (u.side j) else c) (u.side j),u.adjacent⟩

section
variable (c : Bool)
@[shaded] theorem shade_center {X : Type} [Hued X] (u : Input X) : (shade c u).center = u.center := rfl
@[shaded] theorem shade_adjacent {X : Type} [Hued X] (u : Input X) : (shade c u).adjacent = u.adjacent := rfl
@[shaded] theorem read_shade (i : Input (S s)) : read (shade c i) = shade c (read i) := rfl
@[shaded] theorem cells_shade (i : Input (S s)) : cells (shade c i) = shade c (cells i) := rfl
@[shaded] theorem front_shade (i : Input (S s)) : front (shade c i) = shade c (front i) := rfl
@[shaded] theorem sprouts_shade (i : Input (S s)) : sprouts (shade c i) = shade c (sprouts i) := rfl
@[shaded] theorem requests_shade (i : Input (S s)) : requests (shade c i) = shade c (requests i) := rfl
@[shaded] theorem pulse_shade (i : Input (S s)) : pulseRead (shade c i) = shade c (pulseRead i) := rfl
@[shaded] theorem rows_shade (u : Input (Marked s)) : rows (shade c u) = shade c (rows u) := rfl
@[shaded] theorem basis_shade (u : Input (Actor s)) : basis (shade c u) = shade c (basis u) := rfl
@[shaded] theorem repairCells_shade (u : Input (Repair s)) : repairCells (shade c u) = shade c (repairCells u) := rfl
@[shaded] theorem repairActors_shade (u : Input (Repair s)) : repairActors (shade c u) = shade c (repairActors u) := rfl
@[shaded] theorem acting_shade (u : Input (Repair s)) : acting (shade c u) = shade c (acting u) := rfl

theorem shade_side {X : Type} [Hued X] (own : ∀ x : X, Hued.dye (Hued.hue x) x = x) (u : Input X) (j : Bool)
    (a : u.adjacent j = true) : (shade c u).side j = u.side j := by
  change Hued.dye (if u.adjacent j then _ else c) _ = _
  rw [ite_eq_left a,own]

@[shaded] theorem paired_shade (u : Input (Cell s)) (j : Bool) : paired (shade c u) j = paired u j := by
  refine propext (and_congr_right fun h => ?_)
  rw [shade_side c (fun _ => rfl) u j h]
  rfl
@[shaded] theorem cell_kind (u : Input (Cell s)) (j : Bool) : ((shade c u).side j).kind = (u.side j).kind := rfl
@[shaded] theorem cell_addr (u : Input (Cell s)) (j : Bool) : ((shade c u).side j).addr = (u.side j).addr := rfl
@[shaded] theorem cell_age (u : Input (Cell s)) (j : Bool) : ((shade c u).side j).age = (u.side j).age := rfl
@[shaded] theorem cell_doomed (u : Input (Cell s)) (j : Bool) : ((shade c u).side j).doomed = (u.side j).doomed := rfl
@[shaded] theorem cell_growing (u : Input (Cell s)) (j : Bool) : ((shade c u).side j).growing = (u.side j).growing := rfl
@[shaded] theorem cell_creating (u : Input (Cell s)) (j : Bool) : ((shade c u).side j).creating = (u.side j).creating := rfl
@[shaded] theorem cell_size (u : Input (Cell s)) (j : Bool) : ((shade c u).side j).size = (u.side j).size := rfl
@[shaded] theorem cell_dominant (u : Input (Cell s)) (j : Bool) : ((shade c u).side j).dominant = (u.side j).dominant := rfl
@[shaded] theorem cell_stageStart (u : Input (Cell s)) (j : Bool) : ((shade c u).side j).stageStart = (u.side j).stageStart := rfl
@[shaded] theorem cell_stageEnd (u : Input (Cell s)) (j : Bool) : ((shade c u).side j).stageEnd = (u.side j).stageEnd := rfl
@[shaded] theorem cell_frozen (u : Input (Cell s)) (j : Bool) : ((shade c u).side j).frozen = (u.side j).frozen := rfl
@[shaded] theorem actor_kind (u : Input (Actor s)) (j : Bool) : ((shade c u).side j).kind = (u.side j).kind := rfl
@[shaded] theorem actor_addr (u : Input (Actor s)) (j : Bool) : ((shade c u).side j).addr = (u.side j).addr := rfl
@[shaded] theorem actor_age (u : Input (Actor s)) (j : Bool) : ((shade c u).side j).age = (u.side j).age := rfl
@[shaded] theorem actor_doomed (u : Input (Actor s)) (j : Bool) : ((shade c u).side j).doomed = (u.side j).doomed := rfl
@[shaded] theorem actor_growing (u : Input (Actor s)) (j : Bool) : ((shade c u).side j).growing = (u.side j).growing := rfl
@[shaded] theorem actor_creating (u : Input (Actor s)) (j : Bool) : ((shade c u).side j).creating = (u.side j).creating := rfl
@[shaded] theorem actor_size (u : Input (Actor s)) (j : Bool) : ((shade c u).side j).size = (u.side j).size := rfl
@[shaded] theorem actor_dominant (u : Input (Actor s)) (j : Bool) : ((shade c u).side j).dominant = (u.side j).dominant := rfl
@[shaded] theorem actor_stageStart (u : Input (Actor s)) (j : Bool) : ((shade c u).side j).stageStart = (u.side j).stageStart := rfl
@[shaded] theorem actor_stageEnd (u : Input (Actor s)) (j : Bool) : ((shade c u).side j).stageEnd = (u.side j).stageEnd := rfl
@[shaded] theorem actor_frozen (u : Input (Actor s)) (j : Bool) : ((shade c u).side j).frozen = (u.side j).frozen := rfl
@[shaded] theorem actor_depth (u : Input (Actor s)) (j : Bool) : ((shade c u).side j).depth = (u.side j).depth := rfl
@[shaded] theorem actor_dying (u : Input (Actor s)) (j : Bool) : ((shade c u).side j).dying = (u.side j).dying := rfl
@[shaded] theorem actor_wish (u : Input (Actor s)) (j : Bool) : ((shade c u).side j).wish = (u.side j).wish := rfl
@[shaded] theorem actor_createWait (u : Input (Actor s)) (j : Bool) : ((shade c u).side j).createWait = (u.side j).createWait := rfl
@[shaded] theorem repair_kind (u : Input (Repair s)) (j : Bool) : ((shade c u).side j).kind = (u.side j).kind := rfl
@[shaded] theorem repair_addr (u : Input (Repair s)) (j : Bool) : ((shade c u).side j).addr = (u.side j).addr := rfl
@[shaded] theorem repair_age (u : Input (Repair s)) (j : Bool) : ((shade c u).side j).age = (u.side j).age := rfl
@[shaded] theorem repair_doomed (u : Input (Repair s)) (j : Bool) : ((shade c u).side j).doomed = (u.side j).doomed := rfl
@[shaded] theorem repair_growing (u : Input (Repair s)) (j : Bool) : ((shade c u).side j).growing = (u.side j).growing := rfl
@[shaded] theorem repair_creating (u : Input (Repair s)) (j : Bool) : ((shade c u).side j).creating = (u.side j).creating := rfl
@[shaded] theorem repair_size (u : Input (Repair s)) (j : Bool) : ((shade c u).side j).size = (u.side j).size := rfl
@[shaded] theorem repair_dominant (u : Input (Repair s)) (j : Bool) : ((shade c u).side j).dominant = (u.side j).dominant := rfl
@[shaded] theorem repair_stageStart (u : Input (Repair s)) (j : Bool) : ((shade c u).side j).stageStart = (u.side j).stageStart := rfl
@[shaded] theorem repair_stageEnd (u : Input (Repair s)) (j : Bool) : ((shade c u).side j).stageEnd = (u.side j).stageEnd := rfl
@[shaded] theorem repair_frozen (u : Input (Repair s)) (j : Bool) : ((shade c u).side j).frozen = (u.side j).frozen := rfl
@[shaded] theorem repair_depth (u : Input (Repair s)) (j : Bool) : ((shade c u).side j).depth = (u.side j).depth := rfl
@[shaded] theorem repair_dying (u : Input (Repair s)) (j : Bool) : ((shade c u).side j).dying = (u.side j).dying := rfl
@[shaded] theorem repair_wish (u : Input (Repair s)) (j : Bool) : ((shade c u).side j).wish = (u.side j).wish := rfl
@[shaded] theorem repair_createWait (u : Input (Repair s)) (j : Bool) : ((shade c u).side j).createWait = (u.side j).createWait := rfl
@[shaded] theorem repair_healing (u : Input (Repair s)) (j : Bool) : ((shade c u).side j).healing = (u.side j).healing := rfl
@[shaded] theorem repair_decaying (u : Input (Repair s)) (j : Bool) : ((shade c u).side j).decaying = (u.side j).decaying := rfl
@[shaded] theorem sprout_kind (u : Input (Sprout s)) (j : Bool) : ((shade c u).side j).kind = (u.side j).kind := rfl
@[shaded] theorem sprout_addr (u : Input (Sprout s)) (j : Bool) : ((shade c u).side j).addr = (u.side j).addr := rfl
@[shaded] theorem sprout_age (u : Input (Sprout s)) (j : Bool) : ((shade c u).side j).age = (u.side j).age := rfl
@[shaded] theorem sprout_doomed (u : Input (Sprout s)) (j : Bool) : ((shade c u).side j).doomed = (u.side j).doomed := rfl
@[shaded] theorem sprout_growing (u : Input (Sprout s)) (j : Bool) : ((shade c u).side j).growing = (u.side j).growing := rfl
@[shaded] theorem sprout_creating (u : Input (Sprout s)) (j : Bool) : ((shade c u).side j).creating = (u.side j).creating := rfl
@[shaded] theorem sprout_size (u : Input (Sprout s)) (j : Bool) : ((shade c u).side j).size = (u.side j).size := rfl
@[shaded] theorem sprout_dominant (u : Input (Sprout s)) (j : Bool) : ((shade c u).side j).dominant = (u.side j).dominant := rfl
@[shaded] theorem sprout_stageStart (u : Input (Sprout s)) (j : Bool) : ((shade c u).side j).stageStart = (u.side j).stageStart := rfl
@[shaded] theorem sprout_stageEnd (u : Input (Sprout s)) (j : Bool) : ((shade c u).side j).stageEnd = (u.side j).stageEnd := rfl
@[shaded] theorem sprout_frozen (u : Input (Sprout s)) (j : Bool) : ((shade c u).side j).frozen = (u.side j).frozen := rfl
@[shaded] theorem sprout_depth (u : Input (Sprout s)) (j : Bool) : ((shade c u).side j).depth = (u.side j).depth := rfl
@[shaded] theorem sprout_dying (u : Input (Sprout s)) (j : Bool) : ((shade c u).side j).dying = (u.side j).dying := rfl
@[shaded] theorem sprout_wish (u : Input (Sprout s)) (j : Bool) : ((shade c u).side j).wish = (u.side j).wish := rfl
@[shaded] theorem sprout_createWait (u : Input (Sprout s)) (j : Bool) : ((shade c u).side j).createWait = (u.side j).createWait := rfl
@[shaded] theorem sprout_ends (u : Input (Sprout s)) (j : Bool) : ((shade c u).side j).ends = (u.side j).ends := rfl
@[shaded] theorem sprout_dir (u : Input (Sprout s)) (j : Bool) : ((shade c u).side j).dir = (u.side j).dir := rfl
@[shaded] theorem marked_kind (u : Input (Marked s)) (j : Bool) : ((shade c u).side j).kind = (u.side j).kind := rfl
@[shaded] theorem marked_addr (u : Input (Marked s)) (j : Bool) : ((shade c u).side j).addr = (u.side j).addr := rfl
@[shaded] theorem marked_age (u : Input (Marked s)) (j : Bool) : ((shade c u).side j).age = (u.side j).age := rfl
@[shaded] theorem marked_doomed (u : Input (Marked s)) (j : Bool) : ((shade c u).side j).doomed = (u.side j).doomed := rfl
@[shaded] theorem marked_growing (u : Input (Marked s)) (j : Bool) : ((shade c u).side j).growing = (u.side j).growing := rfl
@[shaded] theorem marked_creating (u : Input (Marked s)) (j : Bool) : ((shade c u).side j).creating = (u.side j).creating := rfl
@[shaded] theorem marked_size (u : Input (Marked s)) (j : Bool) : ((shade c u).side j).size = (u.side j).size := rfl
@[shaded] theorem marked_dominant (u : Input (Marked s)) (j : Bool) : ((shade c u).side j).dominant = (u.side j).dominant := rfl
@[shaded] theorem marked_stageStart (u : Input (Marked s)) (j : Bool) : ((shade c u).side j).stageStart = (u.side j).stageStart := rfl
@[shaded] theorem marked_stageEnd (u : Input (Marked s)) (j : Bool) : ((shade c u).side j).stageEnd = (u.side j).stageEnd := rfl
@[shaded] theorem marked_frozen (u : Input (Marked s)) (j : Bool) : ((shade c u).side j).frozen = (u.side j).frozen := rfl
@[shaded] theorem marked_raise (u : Input (Marked s)) (j : Bool) : ((shade c u).side j).raise = (u.side j).raise := rfl
@[shaded] theorem s_1 (u : Input (S s)) (j : Bool) : ((shade c u).side j).1 = (u.side j).1 := rfl
@[shaded] theorem s_2_kind (u : Input (S s)) (j : Bool) : ((shade c u).side j).2.kind = (u.side j).2.kind := rfl
@[shaded] theorem s_2_tick (u : Input (S s)) (j : Bool) : ((shade c u).side j).2.tick = (u.side j).2.tick := rfl
@[shaded] theorem s_2_depth (u : Input (S s)) (j : Bool) : ((shade c u).side j).2.depth = (u.side j).2.depth := rfl
@[shaded] theorem s_2_dying (u : Input (S s)) (j : Bool) : ((shade c u).side j).2.dying = (u.side j).2.dying := rfl
@[shaded] theorem s_2_death (u : Input (S s)) (j : Bool) : ((shade c u).side j).2.death = (u.side j).2.death := rfl
@[shaded] theorem s_2_wish (u : Input (S s)) (j : Bool) : ((shade c u).side j).2.wish = (u.side j).2.wish := rfl
@[shaded] theorem s_2_req (u : Input (S s)) (j : Bool) : ((shade c u).side j).2.req = (u.side j).2.req := rfl
@[shaded] theorem s_2_healing (u : Input (S s)) (j : Bool) : ((shade c u).side j).2.healing = (u.side j).2.healing := rfl
@[shaded] theorem s_2_decaying (u : Input (S s)) (j : Bool) : ((shade c u).side j).2.decaying = (u.side j).2.decaying := rfl
@[shaded] theorem s_2_markWait (u : Input (S s)) (j : Bool) : ((shade c u).side j).2.markWait = (u.side j).2.markWait := rfl
@[shaded] theorem s_2_release (u : Input (S s)) (j : Bool) : ((shade c u).side j).2.release = (u.side j).2.release := rfl
@[shaded] theorem s_2_slowWait (u : Input (S s)) (j : Bool) : ((shade c u).side j).2.slowWait = (u.side j).2.slowWait := rfl
@[shaded] theorem s_2_passive (u : Input (S s)) (j : Bool) : ((shade c u).side j).2.passive = (u.side j).2.passive := rfl
@[shaded] theorem s_2_growWait (u : Input (S s)) (j : Bool) : ((shade c u).side j).2.growWait = (u.side j).2.growWait := rfl
@[shaded] theorem s_2_marchWait (u : Input (S s)) (j : Bool) : ((shade c u).side j).2.marchWait = (u.side j).2.marchWait := rfl
@[shaded] theorem s_2_thawWait (u : Input (S s)) (j : Bool) : ((shade c u).side j).2.thawWait = (u.side j).2.thawWait := rfl
@[shaded] theorem s_2_syncWait (u : Input (S s)) (j : Bool) : ((shade c u).side j).2.syncWait = (u.side j).2.syncWait := rfl
@[shaded] theorem s_2_raise (u : Input (S s)) (j : Bool) : ((shade c u).side j).2.raise = (u.side j).2.raise := rfl
@[shaded] theorem s_2_dir (u : Input (S s)) (j : Bool) : ((shade c u).side j).2.dir = (u.side j).2.dir := rfl
@[shaded] theorem s_2_doomDepth (u : Input (S s)) (j : Bool) : ((shade c u).side j).2.doomDepth = (u.side j).2.doomDepth := rfl
@[shaded] theorem s_2_growDepth (u : Input (S s)) (j : Bool) : ((shade c u).side j).2.growDepth = (u.side j).2.growDepth := rfl
@[shaded] theorem s_2_approval (u : Input (S s)) (j : Bool) : ((shade c u).side j).2.approval = (u.side j).2.approval := rfl
@[shaded] theorem s_2_result (u : Input (S s)) (j : Bool) : ((shade c u).side j).2.result = (u.side j).2.result := rfl
@[shaded] theorem s_2_ends (u : Input (S s)) (j : Bool) : ((shade c u).side j).2.ends = (u.side j).2.ends := rfl
@[shaded] theorem s_2_residence (u : Input (S s)) (j : Bool) : ((shade c u).side j).2.residence = (u.side j).2.residence := rfl
@[shaded] theorem supportsAt_shade (u : Input (Cell s)) (j : Bool) : Seventeen.supportsAt (shade c u) j = Seventeen.supportsAt u j := by
  first | with_reducible rfl | (unfold Seventeen.supportsAt; simp only [shaded]; done) | (unfold Seventeen.supportsAt; simp only [shaded]; with_reducible rfl) | rfl | (unfold Seventeen.supportsAt; simp only [shaded]; rfl)
@[shaded] theorem exposed_shade (u : Input (Cell s)) (j : Bool) : Thirteen.exposed (shade c u) j = Thirteen.exposed u j := by
  first | with_reducible rfl | (unfold Thirteen.exposed; simp only [shaded]; done) | (unfold Thirteen.exposed; simp only [shaded]; with_reducible rfl) | rfl | (unfold Thirteen.exposed; simp only [shaded]; rfl)
@[shaded] theorem protectedEdge_shade (u : Input (Cell s)) (j : Bool) : Thirteen.protectedEdge (shade c u) j = Thirteen.protectedEdge u j := by
  first | with_reducible rfl | (unfold Thirteen.protectedEdge; simp only [shaded]; done) | (unfold Thirteen.protectedEdge; simp only [shaded]; with_reducible rfl) | rfl | (unfold Thirteen.protectedEdge; simp only [shaded]; rfl)
@[shaded] theorem mayMarch_shade (u : Input (Cell s)) : Thirteen.mayMarch (shade c u) = Thirteen.mayMarch u := by
  refine propext (and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun j => forall_congr' fun h => ?_)
  rw [shade_side c (fun _ => rfl) u j h]
  rfl

@[shaded] theorem unsheltered_shade (u : Input (Cell s)) (j : Bool) : unsheltered (shade c u) j = unsheltered u j := by
  first | with_reducible rfl | (unfold unsheltered; simp only [shaded]; done) | (unfold unsheltered; simp only [shaded]; with_reducible rfl) | rfl | (unfold unsheltered; simp only [shaded]; rfl)
@[shaded] theorem observesRear_shade (u : Input (Repair s)) (j : Bool) : Seventeen.observesRear (shade c u) j = Seventeen.observesRear u j := by
  first | with_reducible rfl | (unfold Seventeen.observesRear; simp only [shaded]; done) | (unfold Seventeen.observesRear; simp only [shaded]; with_reducible rfl) | rfl | (unfold Seventeen.observesRear; simp only [shaded]; rfl)
@[shaded] theorem lendsDepth_shade (u : Input (Repair s)) (j : Bool) : Seventeen.lendsDepth (shade c u) j = Seventeen.lendsDepth u j := by
  first | with_reducible rfl | (unfold Seventeen.lendsDepth; simp only [shaded]; done) | (unfold Seventeen.lendsDepth; simp only [shaded]; with_reducible rfl) | rfl | (unfold Seventeen.lendsDepth; simp only [shaded]; rfl)
@[shaded] theorem armLess_shade (u : Input (Actor s)) (j : Bool) : Fourteen.armLess (shade c u) j = Fourteen.armLess u j := by
  first | with_reducible rfl | (unfold Fourteen.armLess; simp only [shaded]; done) | (unfold Fourteen.armLess; simp only [shaded]; with_reducible rfl) | rfl | (unfold Fourteen.armLess; simp only [shaded]; rfl)
@[shaded] theorem permit_shade (u : Input (Actor s)) (j : Bool) : Fourteen.permit (shade c u) j = Fourteen.permit u j := by
  first | with_reducible rfl | (unfold Fourteen.permit; simp only [shaded]; done) | (unfold Fourteen.permit; simp only [shaded]; with_reducible rfl) | rfl | (unfold Fourteen.permit; simp only [shaded]; rfl)
@[shaded] theorem birth_shade (u : Input (Actor s)) : Fourteen.birth (shade c u)  = Fourteen.birth u  := by
  first | with_reducible rfl | (unfold Fourteen.birth; simp only [shaded]; done) | (unfold Fourteen.birth; simp only [shaded]; with_reducible rfl) | rfl | (unfold Fourteen.birth; simp only [shaded]; rfl)
@[shaded] theorem interior_shade (u : Input (Actor s)) (j : Bool) : Fourteen.interior (shade c u) j = Fourteen.interior u j := by
  first | with_reducible rfl | (unfold Fourteen.interior; simp only [shaded]; done) | (unfold Fourteen.interior; simp only [shaded]; with_reducible rfl) | rfl | (unfold Fourteen.interior; simp only [shaded]; rfl)
@[shaded] theorem armSupport_shade (u : Input (Actor s)) (j : Bool) : Fourteen.armSupport (shade c u) j = Fourteen.armSupport u j := by
  first | with_reducible rfl | (unfold Fourteen.armSupport; simp only [shaded]; done) | (unfold Fourteen.armSupport; simp only [shaded]; with_reducible rfl) | rfl | (unfold Fourteen.armSupport; simp only [shaded]; rfl)
@[shaded] theorem canOffer_shade (u : Input (Actor s)) (j : Bool) (g : Bool) : Fourteen.canOffer (shade c u) j g = Fourteen.canOffer u j g := by
  first | with_reducible rfl | (unfold Fourteen.canOffer; simp only [shaded]; done) | (unfold Fourteen.canOffer; simp only [shaded]; with_reducible rfl) | rfl | (unfold Fourteen.canOffer; simp only [shaded]; rfl)
@[shaded] theorem memberWish_shade (u : Input (Repair s)) (j : Bool) : Seventeen.memberWish (shade c u) j = Seventeen.memberWish u j := by
  first | with_reducible rfl | (unfold Seventeen.memberWish; simp only [shaded]; done) | (unfold Seventeen.memberWish; simp only [shaded]; with_reducible rfl) | rfl | (unfold Seventeen.memberWish; simp only [shaded]; rfl)
@[shaded] theorem offer_shade (u : Input (Repair s)) (j : Bool) : Seventeen.offer (shade c u) j = Seventeen.offer u j := by
  first | with_reducible rfl | (unfold Seventeen.offer; simp only [shaded]; done) | (unfold Seventeen.offer; simp only [shaded]; with_reducible rfl) | rfl | (unfold Seventeen.offer; simp only [shaded]; rfl)
@[shaded] theorem blindPulse_shade (u : Input (Marked s)) (j : Bool) : Seventeen.blindPulse (shade c u) j = Seventeen.blindPulse u j := by
  first | with_reducible rfl | (unfold Seventeen.blindPulse; simp only [shaded]; done) | (unfold Seventeen.blindPulse; simp only [shaded]; with_reducible rfl) | rfl | (unfold Seventeen.blindPulse; simp only [shaded]; rfl)
@[shaded] theorem ask_shade (u : Input (Marked s)) (j : Bool) : Seventeen.ask (shade c u) j = Seventeen.ask u j := by
  first | with_reducible rfl | (unfold Seventeen.ask; simp only [shaded]; done) | (unfold Seventeen.ask; simp only [shaded]; with_reducible rfl) | rfl | (unfold Seventeen.ask; simp only [shaded]; rfl)
@[shaded] theorem moves_shade (u : Input (Marked s)) (m : Bool → Depth) : Seventeen.moves (shade c u) m = Seventeen.moves u m := by
  refine propext (exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_)
  refine and_congr (forall_congr' fun r => and_congr_right fun h => ?_) Iff.rfl
  rw [shade_side c (fun _ => rfl) u r h]
  rfl

@[shaded] theorem discrepancy_shade (u : Input (Cell s)) (j : Bool) : Fourteen.discrepancy (shade c u) j = Fourteen.discrepancy u j := by
  first | with_reducible rfl | (unfold Fourteen.discrepancy; simp only [shaded]; done) | (unfold Fourteen.discrepancy; simp only [shaded]; with_reducible rfl) | rfl | (unfold Fourteen.discrepancy; simp only [shaded]; rfl)
@[shaded] theorem receives_shade (u : Input (Cell s)) (j : Bool) : Fourteen.receives (shade c u) j = Fourteen.receives u j := by
  first | with_reducible rfl | (unfold Fourteen.receives; simp only [shaded]; done) | (unfold Fourteen.receives; simp only [shaded]; with_reducible rfl) | rfl | (unfold Fourteen.receives; simp only [shaded]; rfl)
@[shaded] theorem leftNearer_shade (u : Input (Cell s)) : Fourteen.leftNearer (shade c u)  = Fourteen.leftNearer u  := by
  first | with_reducible rfl | (unfold Fourteen.leftNearer; simp only [shaded]; done) | (unfold Fourteen.leftNearer; simp only [shaded]; with_reducible rfl) | rfl | (unfold Fourteen.leftNearer; simp only [shaded]; rfl)
@[shaded] theorem anyExposed_shade (u : Input (Repair s)) : Fourteen.anyExposed (shade c u)  = Fourteen.anyExposed u  := by
  first | with_reducible rfl | (unfold Fourteen.anyExposed; simp only [shaded]; done) | (unfold Fourteen.anyExposed; simp only [shaded]; with_reducible rfl) | rfl | (unfold Fourteen.anyExposed; simp only [shaded]; rfl)
@[shaded] theorem higher_shade (u : Input (Repair s)) : Fourteen.higher (shade c u)  = Fourteen.higher u  := by
  first | with_reducible rfl | (unfold Fourteen.higher; simp only [shaded]; done) | (unfold Fourteen.higher; simp only [shaded]; with_reducible rfl) | rfl | (unfold Fourteen.higher; simp only [shaded]; rfl)
@[shaded] theorem higherLive_shade (u : Input (Repair s)) : Gap15.higherLive (shade c u)  = Gap15.higherLive u  := by
  first | with_reducible rfl | (unfold Gap15.higherLive; simp only [shaded]; done) | (unfold Gap15.higherLive; simp only [shaded]; with_reducible rfl) | rfl | (unfold Gap15.higherLive; simp only [shaded]; rfl)
@[shaded] theorem quickMark_shade (u : Input (Repair s)) (w : Counter Gap15.markDelay) : Gap15.quickMark (shade c u) w = Gap15.quickMark u w := by
  first | with_reducible rfl | (unfold Gap15.quickMark; simp only [shaded]; done) | (unfold Gap15.quickMark; simp only [shaded]; with_reducible rfl) | rfl | (unfold Gap15.quickMark; simp only [shaded]; rfl)
@[shaded] theorem slowMark_shade (u : Input (Repair s)) (w : Counter Gap15.markDelay) : Gap15.slowMark (shade c u) w = Gap15.slowMark u w := by
  first | with_reducible rfl | (unfold Gap15.slowMark; simp only [shaded]; done) | (unfold Gap15.slowMark; simp only [shaded]; with_reducible rfl) | rfl | (unfold Gap15.slowMark; simp only [shaded]; rfl)
@[shaded] theorem pinWrite_shade (u : Input (Marked s)) (p : Counter coolTime) : pinWrite (shade c u) p = pinWrite u p := by
  unfold pinWrite
  refine ite_congr (blindPulse_shade c u _) (fun _ => by rw [ask_shade]) fun _ => ?_
  refine ite_congr (blindPulse_shade c u _) (fun _ => by rw [ask_shade]) fun _ => ?_
  refine ite_congr (discrepancy_shade c (rows u) _) (fun _ => by rw [ask_shade]) fun _ => ?_
  refine ite_congr (discrepancy_shade c (rows u) _) (fun _ => by rw [ask_shade]) fun _ => ?_
  exact dite_congr (leftNearer_shade c (rows u)) (fun _ => rfl) fun _ =>
    dite_congr (receives_shade c (rows u) _) (fun _ => rfl) fun _ => rfl

@[shaded] theorem marchStep_shade (u : Input (Cell s)) (z : Counter p₁) : marchStep (shade c u) z = marchStep u z := by
  first | with_reducible rfl | (unfold marchStep; simp only [shaded]; done) | (unfold marchStep; simp only [shaded]; with_reducible rfl) | rfl | (unfold marchStep; simp only [shaded]; rfl)
@[shaded] theorem service_shade (u : Input (Repair s)) (w : Counter Gap15.markDelay) (q : Counter releaseDelay) : service (shade c u) w q = service u w q := by
  first | with_reducible rfl | (unfold service; simp only [shaded]; done) | (unfold service; simp only [shaded]; with_reducible rfl) | rfl | (unfold service; simp only [shaded]; rfl)
@[shaded] theorem challengedHere_shade (u : Input (Sprout s)) (j : Bool) : challengedHere (shade c u) j = challengedHere u j := by
  first | with_reducible rfl | (unfold challengedHere; simp only [shaded]; done) | (unfold challengedHere; simp only [shaded]; with_reducible rfl) | rfl | (unfold challengedHere; simp only [shaded]; rfl)
@[shaded] theorem lackSide_shade (u : Input (S s)) : lackSide (shade c u)  = lackSide u  := by
  first | with_reducible rfl | (unfold lackSide; simp only [shaded]; done) | (unfold lackSide; simp only [shaded]; with_reducible rfl) | rfl | (unfold lackSide; simp only [shaded]; rfl)
@[shaded] theorem freezeStep_shade (u : Input (S s)) : freezeStep (shade c u)  = freezeStep u  := by
  first | with_reducible rfl | (unfold freezeStep; simp only [shaded]; done) | (unfold freezeStep; simp only [shaded]; with_reducible rfl) | rfl | (unfold freezeStep; simp only [shaded]; rfl)
@[shaded] theorem movement_shade (u : Input (S s)) : movement (shade c u)  = movement u  := by
  first | with_reducible rfl | (unfold movement; simp only [shaded]; done) | (unfold movement; simp only [shaded]; with_reducible rfl) | rfl | (unfold movement; simp only [shaded]; rfl)
@[shaded] theorem witness_shade (i : Input (S s)) (j : Bool) : Gate.witness (shade c i) j = Gate.witness i j := by
  refine propext (and_congr_right fun h => and_congr (by simp only [shaded]) (and_congr ?_ Iff.rfl))
  rw [cells_shade,shade_side c (fun _ => rfl) (cells i) j h]
  rfl

@[shaded] theorem bears_shade (u : Input (S s)) (v : Input Gate.Timer) (j : Bool) : Gate.bears (shade c u) v j = Gate.bears u v j := by
  first | with_reducible rfl | (unfold Gate.bears; simp only [shaded]; done) | (unfold Gate.bears; simp only [shaded]; with_reducible rfl) | rfl | (unfold Gate.bears; simp only [shaded]; rfl)
@[shaded] theorem eligible_shade (u : Input (S s)) (v : Input Gate.Timer) : Gate.eligible (shade c u) v = Gate.eligible u v := by
  first | with_reducible rfl | (unfold Gate.eligible; simp only [shaded]; done) | (unfold Gate.eligible; simp only [shaded]; with_reducible rfl) | rfl | (unfold Gate.eligible; simp only [shaded]; rfl)
@[shaded] theorem clock_shade (u : Input (S s)) (v : Input Gate.Timer) : Gate.clock (shade c u) v = Gate.clock u v := by
  first | with_reducible rfl | (unfold Gate.clock; simp only [shaded]; done) | (unfold Gate.clock; simp only [shaded]; with_reducible rfl) | rfl | (unfold Gate.clock; simp only [shaded]; rfl)
@[shaded] theorem ready_shade (u : Input (S s)) (v : Input Gate.Timer) : Gate.ready (shade c u) v = Gate.ready u v := by
  first | with_reducible rfl | (unfold Gate.ready; simp only [shaded]; done) | (unfold Gate.ready; simp only [shaded]; with_reducible rfl) | rfl | (unfold Gate.ready; simp only [shaded]; rfl)
@[shaded] theorem slots_shade (u : Input (S s)) : slots (shade c u)  = slots u  := by
  first | with_reducible rfl | (unfold slots; simp only [shaded]; done) | (unfold slots; simp only [shaded]; with_reducible rfl) | rfl | (unfold slots; simp only [shaded]; rfl)
@[shaded] theorem syncClock_shade (u : Input (S s)) : syncClock (shade c u)  = syncClock u  := by
  first | with_reducible rfl | (unfold syncClock; simp only [shaded]; done) | (unfold syncClock; simp only [shaded]; with_reducible rfl) | rfl | (unfold syncClock; simp only [shaded]; rfl)
@[shaded] theorem permitted_shade (u : Input (S s)) : permitted (shade c u)  = permitted u  := by
  first | with_reducible rfl | (unfold permitted; simp only [shaded]; done) | (unfold permitted; simp only [shaded]; with_reducible rfl) | rfl | (unfold permitted; simp only [shaded]; rfl)
@[shaded] theorem rephase_shade (u : Input (S s)) : rephase (shade c u)  = rephase u  := by
  first | with_reducible rfl | (unfold rephase; simp only [shaded]; done) | (unfold rephase; simp only [shaded]; with_reducible rfl) | rfl | (unfold rephase; simp only [shaded]; rfl)
@[shaded] theorem controlStep_shade (u : Input (S s)) : controlStep (shade c u)  = controlStep u  := by
  first | with_reducible rfl | (unfold controlStep; simp only [shaded]; done) | (unfold controlStep; simp only [shaded]; with_reducible rfl) | rfl | (unfold controlStep; simp only [shaded]; rfl)
@[shaded] theorem lends_shade (u : Input (S s)) (j : Bool) : lends (shade c u) j = lends u j := by
  first | with_reducible rfl | (unfold lends; simp only [shaded]; done) | (unfold lends; simp only [shaded]; with_reducible rfl) | rfl | (unfold lends; simp only [shaded]; rfl)
@[shaded] theorem depthStep_shade (u : Input (S s)) (j : Bool) : depthStep (shade c u) j = depthStep u j := by
  first | with_reducible rfl | (unfold depthStep; simp only [shaded]; done) | (unfold depthStep; simp only [shaded]; with_reducible rfl) | rfl | (unfold depthStep; simp only [shaded]; rfl)
@[shaded] theorem watchStep_shade (u : Input (S s)) (j : Bool) : watchStep (shade c u) j = watchStep u j := by
  first | with_reducible rfl | (unfold watchStep; simp only [shaded]; done) | (unfold watchStep; simp only [shaded]; with_reducible rfl) | rfl | (unfold watchStep; simp only [shaded]; rfl)
@[shaded] theorem birthStep_shade (u : Input (S s)) : birthStep (shade c u)  = birthStep u  := by
  first | with_reducible rfl | (unfold birthStep; simp only [shaded]; done) | (unfold birthStep; simp only [shaded]; with_reducible rfl) | rfl | (unfold birthStep; simp only [shaded]; rfl)
@[shaded] theorem alike_shade (u : Input (S s)) (j : Bool) : alike (shade c u) j = alike u j := by
  first | with_reducible rfl | (unfold alike; simp only [shaded]; done) | (unfold alike; simp only [shaded]; with_reducible rfl) | rfl | (unfold alike; simp only [shaded]; rfl)
@[shaded] theorem recalls_shade (u : Input (S s)) : recalls (shade c u) = recalls u := by
  first | with_reducible rfl | (unfold recalls; simp only [shaded]; done) | (unfold recalls; simp only [shaded]; with_reducible rfl) | rfl | (unfold recalls; simp only [shaded]; rfl)
@[shaded] theorem hueMark_shade (u : Input (S s)) (j : Bool) : hueMark (shade c u) j = hueMark u j := by
  first | with_reducible rfl | (unfold hueMark; simp only [shaded]; done) | (unfold hueMark; simp only [shaded]; with_reducible rfl) | rfl | (unfold hueMark; simp only [shaded]; rfl)
@[shaded] theorem hueMarks_shade (u : Input (S s)) : hueMarks (shade c u) = hueMarks u := by
  first | with_reducible rfl | (unfold hueMarks; simp only [shaded]; done) | (unfold hueMarks; simp only [shaded]; with_reducible rfl) | rfl | (unfold hueMarks; simp only [shaded]; rfl)
@[shaded] theorem cedes_shade (u : Input (S s)) (j : Bool) : cedes (shade c u) j = cedes u j := by
  first | with_reducible rfl | (unfold cedes; simp only [shaded]; done) | (unfold cedes; simp only [shaded]; with_reducible rfl) | rfl | (unfold cedes; simp only [shaded]; rfl)
@[shaded] theorem rival_shade (u : Input (S s)) : rival (shade c u)  = rival u  := by
  first | with_reducible rfl | (unfold rival; simp only [shaded]; done) | (unfold rival; simp only [shaded]; with_reducible rfl) | rfl | (unfold rival; simp only [shaded]; rfl)
@[shaded] theorem extending_shade (u : Input (S s)) (j : Bool) : extending (shade c u) j = extending u j := by
  first | with_reducible rfl | (unfold extending; simp only [shaded]; done) | (unfold extending; simp only [shaded]; with_reducible rfl) | rfl | (unfold extending; simp only [shaded]; rfl)
@[shaded] theorem growingTo_shade (u : Input (S s)) (j : Bool) : growingTo (shade c u) j = growingTo u j := by
  first | with_reducible rfl | (unfold growingTo; simp only [shaded]; done) | (unfold growingTo; simp only [shaded]; with_reducible rfl) | rfl | (unfold growingTo; simp only [shaded]; rfl)
@[shaded] theorem facing_shade (u : Input (S s)) : facing (shade c u)  = facing u  := by
  first | with_reducible rfl | (unfold facing; simp only [shaded]; done) | (unfold facing; simp only [shaded]; with_reducible rfl) | rfl | (unfold facing; simp only [shaded]; rfl)
@[shaded] theorem addSeat_shade (u : Input (S s)) : addSeat (shade c u)  = addSeat u  := by
  first | with_reducible rfl | (unfold addSeat; simp only [shaded]; done) | (unfold addSeat; simp only [shaded]; with_reducible rfl) | rfl | (unfold addSeat; simp only [shaded]; rfl)
@[shaded] theorem edgeCredit_shade (u : Input (S s)) : edgeCredit (shade c u)  = edgeCredit u  := by
  first | with_reducible rfl | (unfold edgeCredit; simp only [shaded]; done) | (unfold edgeCredit; simp only [shaded]; with_reducible rfl) | rfl | (unfold edgeCredit; simp only [shaded]; rfl)
@[shaded] theorem announces_shade (u : Input (S s)) (j : Bool) : announces (shade c u) j = announces u j := by
  first | with_reducible rfl | (unfold announces; simp only [shaded]; done) | (unfold announces; simp only [shaded]; with_reducible rfl) | rfl | (unfold announces; simp only [shaded]; rfl)
@[shaded] theorem wishStep_shade (u : Input (S s)) (j : Bool) : wishStep (shade c u) j = wishStep u j := by
  first | with_reducible rfl | (unfold wishStep; simp only [shaded]; done) | (unfold wishStep; simp only [shaded]; with_reducible rfl) | rfl | (unfold wishStep; simp only [shaded]; rfl)
@[shaded] theorem bold₀_shade (u : Input (S s)) (j : Bool) : bold₀ (shade c u) j = bold₀ u j := by
  first | with_reducible rfl | (unfold bold₀; simp only [shaded]; done) | (unfold bold₀; simp only [shaded]; with_reducible rfl) | rfl | (unfold bold₀; simp only [shaded]; rfl)
@[shaded] theorem kin_shade (u : Input (S s)) (j : Bool) : kin (shade c u) j = kin u j := by
  first | with_reducible rfl | (unfold kin; simp only [shaded]; done) | (unfold kin; simp only [shaded]; with_reducible rfl) | rfl | (unfold kin; simp only [shaded]; rfl)
@[shaded] theorem bold_shade (u : Input (S s)) (j : Bool) : bold (shade c u) j = bold u j := by
  first | with_reducible rfl | (unfold bold; simp only [shaded]; done) | (unfold bold; simp only [shaded]; with_reducible rfl) | rfl | (unfold bold; simp only [shaded]; rfl)
@[shaded] theorem requestsStep_shade (u : Input (S s)) (j : Bool) : requestsStep (shade c u) j = requestsStep u j := by
  first | with_reducible rfl | (unfold requestsStep; simp only [shaded]; done) | (unfold requestsStep; simp only [shaded]; with_reducible rfl) | rfl | (unfold requestsStep; simp only [shaded]; rfl)
@[shaded] theorem onFace_shade (u : Input (S s)) (j : Bool) : onFace (shade c u) j = onFace u j := by
  first | with_reducible rfl | (unfold onFace; simp only [shaded]; done) | (unfold onFace; simp only [shaded]; with_reducible rfl) | rfl | (unfold onFace; simp only [shaded]; rfl)
@[shaded] theorem endsStep_shade (u : Input (S s)) (j : Bool) : endsStep (shade c u) j = endsStep u j := by
  first | with_reducible rfl | (unfold endsStep; simp only [shaded]; done) | (unfold endsStep; simp only [shaded]; with_reducible rfl) | rfl | (unfold endsStep; simp only [shaded]; rfl)
@[shaded] theorem dirStep_shade (u : Input (S s)) : dirStep (shade c u)  = dirStep u  := by
  first | with_reducible rfl | (unfold dirStep; simp only [shaded]; done) | (unfold dirStep; simp only [shaded]; with_reducible rfl) | rfl | (unfold dirStep; simp only [shaded]; rfl)
@[shaded] theorem sizeStep_shade (u : Input (S s)) (a : Age s) : sizeStep (shade c u) a = sizeStep u a := by
  first | with_reducible rfl | (unfold sizeStep; simp only [shaded]; done) | (unfold sizeStep; simp only [shaded]; with_reducible rfl) | rfl | (unfold sizeStep; simp only [shaded]; rfl)
@[shaded] theorem timed_shade (u : Input (S s)) (j : Bool) (g : Bool) : timed (shade c u) j g = timed u j g := by
  first | with_reducible rfl | (unfold timed; simp only [shaded]; done) | (unfold timed; simp only [shaded]; with_reducible rfl) | rfl | (unfold timed; simp only [shaded]; rfl)
@[shaded] theorem attached_shade (u : Input (S s)) (j : Bool) (g : Bool) : attached (shade c u) j g = attached u j g := by
  first | with_reducible rfl | (unfold attached; simp only [shaded]; done) | (unfold attached; simp only [shaded]; with_reducible rfl) | rfl | (unfold attached; simp only [shaded]; rfl)
@[shaded] theorem extRequest_shade (u : Input (S s)) (j : Bool) (g : Bool) : extRequest (shade c u) j g = extRequest u j g := by
  first | with_reducible rfl | (unfold extRequest; simp only [shaded]; done) | (unfold extRequest; simp only [shaded]; with_reducible rfl) | rfl | (unfold extRequest; simp only [shaded]; rfl)
@[shaded] theorem dueExt_shade (u : Input (S s)) (j : Bool) (g : Bool) : dueExt (shade c u) j g = dueExt u j g := by
  first | with_reducible rfl | (unfold dueExt; simp only [shaded]; done) | (unfold dueExt; simp only [shaded]; with_reducible rfl) | rfl | (unfold dueExt; simp only [shaded]; rfl)
@[shaded] theorem growTick_shade (u : Input (S s)) (j : Bool) (g : Bool) : growTick (shade c u) j g = growTick u j g := by
  first | with_reducible rfl | (unfold growTick; simp only [shaded]; done) | (unfold growTick; simp only [shaded]; with_reducible rfl) | rfl | (unfold growTick; simp only [shaded]; rfl)
@[shaded] theorem extPressure_shade (u : Input (S s)) : extPressure (shade c u)  = extPressure u  := by
  first | with_reducible rfl | (unfold extPressure; simp only [shaded]; done) | (unfold extPressure; simp only [shaded]; with_reducible rfl) | rfl | (unfold extPressure; simp only [shaded]; rfl)
@[shaded] theorem atCut_shade (u : Input (S s)) : atCut (shade c u)  = atCut u  := by
  first | with_reducible rfl | (unfold atCut; simp only [shaded]; done) | (unfold atCut; simp only [shaded]; with_reducible rfl) | rfl | (unfold atCut; simp only [shaded]; rfl)
@[shaded] theorem armCut_shade (u : Input (S s)) : armCut (shade c u)  = armCut u  := by
  first | with_reducible rfl | (unfold armCut; simp only [shaded]; done) | (unfold armCut; simp only [shaded]; with_reducible rfl) | rfl | (unfold armCut; simp only [shaded]; rfl)
@[shaded] theorem armWait_shade (u : Input (S s)) : armWait (shade c u)  = armWait u  := by
  first | with_reducible rfl | (unfold armWait; simp only [shaded]; done) | (unfold armWait; simp only [shaded]; with_reducible rfl) | rfl | (unfold armWait; simp only [shaded]; rfl)
@[shaded] theorem pressure_shade (u : Input (S s)) : pressure (shade c u)  = pressure u  := by
  first | with_reducible rfl | (unfold pressure; simp only [shaded]; done) | (unfold pressure; simp only [shaded]; with_reducible rfl) | rfl | (unfold pressure; simp only [shaded]; rfl)
@[shaded] theorem marksKill_shade (u : Input (S s)) : marksKill (shade c u)  = marksKill u  := by
  first | with_reducible rfl | (unfold marksKill; simp only [shaded]; done) | (unfold marksKill; simp only [shaded]; with_reducible rfl) | rfl | (unfold marksKill; simp only [shaded]; rfl)
@[shaded] theorem purgeHere_shade (u : Input (S s)) : purgeHere (shade c u)  = purgeHere u  := by
  first | with_reducible rfl | (unfold purgeHere; simp only [shaded]; done) | (unfold purgeHere; simp only [shaded]; with_reducible rfl) | rfl | (unfold purgeHere; simp only [shaded]; rfl)
@[shaded] theorem charged_shade (u : Input (S s)) : charged (shade c u)  = charged u  := by
  first | with_reducible rfl | (unfold charged; simp only [shaded]; done) | (unfold charged; simp only [shaded]; with_reducible rfl) | rfl | (unfold charged; simp only [shaded]; rfl)
@[shaded] theorem timerOut_shade (u : Input (S s)) : timerOut (shade c u)  = timerOut u  := by
  first | with_reducible rfl | (unfold timerOut; simp only [shaded]; done) | (unfold timerOut; simp only [shaded]; with_reducible rfl) | rfl | (unfold timerOut; simp only [shaded]; rfl)
@[shaded] theorem terminal_shade (u : Input (S s)) : terminal (shade c u)  = terminal u  := by
  first | with_reducible rfl | (unfold terminal; simp only [shaded]; done) | (unfold terminal; simp only [shaded]; with_reducible rfl) | rfl | (unfold terminal; simp only [shaded]; rfl)
@[shaded] theorem safeCut_shade (i : Input (S s)) : safeCut (shade c i) = safeCut i := by
  refine propext (forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun j => forall_congr' fun h => ?_)
  change (((cells (shade c i)).side j).kind = _ → _ → acceptsCut _ ((cells (shade c i)).side j)) ↔ _
  rw [cells_shade,shade_side c (fun _ => rfl) (cells i) j h]
  rfl

@[shaded] theorem paidCut_shade (u : Input (S s)) : paidCut (shade c u)  = paidCut u  := by
  first | with_reducible rfl | (unfold paidCut; simp only [shaded]; done) | (unfold paidCut; simp only [shaded]; with_reducible rfl) | rfl | (unfold paidCut; simp only [shaded]; rfl)
@[shaded] theorem preparatory_shade (u : Input (S s)) : preparatory (shade c u)  = preparatory u  := by
  first | with_reducible rfl | (unfold preparatory; simp only [shaded]; done) | (unfold preparatory; simp only [shaded]; with_reducible rfl) | rfl | (unfold preparatory; simp only [shaded]; rfl)
@[shaded] theorem onHold_shade (u : Input (S s)) : onHold (shade c u)  = onHold u  := by
  first | with_reducible rfl | (unfold onHold; simp only [shaded]; done) | (unfold onHold; simp only [shaded]; with_reducible rfl) | rfl | (unfold onHold; simp only [shaded]; rfl)
@[shaded] theorem armTurn_shade (u : Input (S s)) : armTurn (shade c u)  = armTurn u  := by
  first | with_reducible rfl | (unfold armTurn; simp only [shaded]; done) | (unfold armTurn; simp only [shaded]; with_reducible rfl) | rfl | (unfold armTurn; simp only [shaded]; rfl)
@[shaded] theorem armHold_shade (u : Input (S s)) : armHold (shade c u)  = armHold u  := by
  first | with_reducible rfl | (unfold armHold; simp only [shaded]; done) | (unfold armHold; simp only [shaded]; with_reducible rfl) | rfl | (unfold armHold; simp only [shaded]; rfl)
@[shaded] theorem marchClock_shade (u : Input (S s)) : marchClock (shade c u)  = marchClock u  := by
  first | with_reducible rfl | (unfold marchClock; simp only [shaded]; done) | (unfold marchClock; simp only [shaded]; with_reducible rfl) | rfl | (unfold marchClock; simp only [shaded]; rfl)
@[shaded] theorem expelled_shade (i : Input (S s)) : expelled (shade c i) = expelled i := by
  refine propext (and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => exists_congr fun j =>
    and_assoc.trans (Iff.trans (and_congr_right fun h => ?_) and_assoc.symm))
  rw [cells_shade,shade_side c (fun _ => rfl) (cells i) j h]
  rfl
@[shaded] theorem ending_shade (u : Input (S s)) : ending (shade c u)  = ending u  := by
  first | with_reducible rfl | (unfold ending; simp only [shaded]; done) | (unfold ending; simp only [shaded]; with_reducible rfl) | rfl | (unfold ending; simp only [shaded]; rfl)
@[shaded] theorem decision_shade (u : Input (S s)) : decision (shade c u)  = decision u  := by
  first | with_reducible rfl | (unfold decision; simp only [shaded]; done) | (unfold decision; simp only [shaded]; with_reducible rfl) | rfl | (unfold decision; simp only [shaded]; rfl)
@[shaded] theorem fieldPort_shade (u : Input (S s)) (j : Bool) : fieldPort (shade c u) j = fieldPort u j := by
  first | with_reducible rfl | (unfold fieldPort; simp only [shaded]; done) | (unfold fieldPort; simp only [shaded]; with_reducible rfl) | rfl | (unfold fieldPort; simp only [shaded]; rfl)
@[shaded] theorem relief_shade (i : Input (S s)) : relief (shade c i) = relief i := by
  refine propext (and_congr_right fun _ => exists_congr fun j => and_congr_right fun h => ?_)
  rw [cells_shade,shade_side c (fun _ => rfl) (cells i) j h]
  rfl

theorem track_doom (i : Input (S s)) (j : Bool) : doomTrack ((shade c i).side j).2 = doomTrack (i.side j).2 := rfl
theorem track_grow (g : Bool) (i : Input (S s)) (j : Bool) : growTrack g ((shade c i).side j).2 = growTrack g (i.side j).2 := rfl
@[shaded] theorem count_doom (i : Input (S s)) (j : Bool) : fieldCount (shade c i) doomTrack j = fieldCount i doomTrack j := by
  unfold fieldCount; simp only [shaded,track_doom]
@[shaded] theorem grants_doom (i : Input (S s)) (j : Bool) : grantsBit (shade c i) doomTrack j = grantsBit i doomTrack j := by
  unfold grantsBit; simp only [shaded,track_doom]
@[shaded] theorem bit_doom (i : Input (S s)) : fieldBit (shade c i) doomTrack = fieldBit i doomTrack := by
  unfold fieldBit; simp only [shaded,track_doom]
@[shaded] theorem cleared_shade (i : Input (S s)) : cleared (shade c i) = cleared i := by
  unfold cleared; simp only [shaded]
theorem display_shade (o : Option Bool) (i : Input (S s)) (j : Bool) : Lantern.display o ((shade c i).side j).2 = Lantern.display o (i.side j).2 := by
  cases o <;> rfl
@[shaded] theorem admits_shade (o : Option Bool) (i : Input (S s)) (j : Bool) : Lantern.admits (shade c i) o j = Lantern.admits i o j := by
  unfold Lantern.admits; simp only [shaded,display_shade]
@[shaded] theorem physical_shade (o : Option Bool) (i : Input (S s)) : Lantern.physical (shade c i) o = Lantern.physical i o := by
  unfold Lantern.physical; simp only [shaded,display_shade]

@[shaded] theorem keepDoom_shade (u : Input (S s)) : keepDoom (shade c u)  = keepDoom u  := by
  first | with_reducible rfl | (unfold keepDoom; simp only [shaded]; done) | (unfold keepDoom; simp only [shaded]; with_reducible rfl) | rfl | (unfold keepDoom; simp only [shaded]; rfl)
@[shaded] theorem headDoom_shade (u : Input (S s)) : headDoom (shade c u)  = headDoom u  := by
  first | with_reducible rfl | (unfold headDoom; simp only [shaded]; done) | (unfold headDoom; simp only [shaded]; with_reducible rfl) | rfl | (unfold headDoom; simp only [shaded]; rfl)
@[shaded] theorem keepGrow_shade (u : Input (S s)) (j : Bool) : keepGrow (shade c u) j = keepGrow u j := by
  first | with_reducible rfl | (unfold keepGrow; simp only [shaded]; done) | (unfold keepGrow; simp only [shaded]; with_reducible rfl) | rfl | (unfold keepGrow; simp only [shaded]; rfl)
@[shaded] theorem keepTone_shade (u : Input (S s)) : keepTone (shade c u)  = keepTone u  := by
  first | with_reducible rfl | (unfold keepTone; simp only [shaded]; done) | (unfold keepTone; simp only [shaded]; with_reducible rfl) | rfl | (unfold keepTone; simp only [shaded]; rfl)
@[shaded] theorem fromLeft_shade (u : Input (S s)) (x : Bool) (y : Bool) : Lantern.fromLeft (shade c u) x y = Lantern.fromLeft u x y := by
  first | with_reducible rfl | (unfold Lantern.fromLeft; simp only [shaded]; done) | (unfold Lantern.fromLeft; simp only [shaded]; with_reducible rfl) | rfl | (unfold Lantern.fromLeft; simp only [shaded]; rfl)
@[shaded] theorem fromRight_shade (u : Input (S s)) (x : Bool) (y : Bool) : Lantern.fromRight (shade c u) x y = Lantern.fromRight u x y := by
  first | with_reducible rfl | (unfold Lantern.fromRight; simp only [shaded]; done) | (unfold Lantern.fromRight; simp only [shaded]; with_reducible rfl) | rfl | (unfold Lantern.fromRight; simp only [shaded]; rfl)
@[shaded] theorem lane_shade (u : Input (S s)) (x : Bool) (y : Bool) : Lantern.lane (shade c u) x y = Lantern.lane u x y := by
  first | with_reducible rfl | (unfold Lantern.lane; simp only [shaded]; done) | (unfold Lantern.lane; simp only [shaded]; with_reducible rfl) | rfl | (unfold Lantern.lane; simp only [shaded]; rfl)
@[shaded] theorem ageOut_shade (u : Input (S s)) : ageOut (shade c u)  = ageOut u  := by
  first | with_reducible rfl | (unfold ageOut; simp only [shaded]; done) | (unfold ageOut; simp only [shaded]; with_reducible rfl) | rfl | (unfold ageOut; simp only [shaded]; rfl)
@[shaded] theorem dominantStep_shade (u : Input (S s)) : dominantStep (shade c u)  = dominantStep u  := by
  first | with_reducible rfl | (unfold dominantStep; simp only [shaded]; done) | (unfold dominantStep; simp only [shaded]; with_reducible rfl) | rfl | (unfold dominantStep; simp only [shaded]; rfl)
@[shaded] theorem live_shade (i : Input (S s)) : liveCore (shade c i) = liveCore i := by
  refine Subtype.ext ?_
  unfold liveCore
  simp only [shaded]

@[shaded] theorem finishCore_shade (u : Input (S s)) : finishCore (shade c u)  = finishCore u  := by
  first | with_reducible rfl | (unfold finishCore; simp only [shaded]; done) | (unfold finishCore; simp only [shaded]; with_reducible rfl) | rfl | (unfold finishCore; simp only [shaded]; rfl)
@[shaded] theorem killed_shade (u : Input (S s)) : killed (shade c u)  = killed u  := by
  first | with_reducible rfl | (unfold killed; simp only [shaded]; done) | (unfold killed; simp only [shaded]; with_reducible rfl) | rfl | (unfold killed; simp only [shaded]; rfl)
@[shaded] theorem retired_shade (u : Input (S s)) (t : Timer p₁) : retired (shade c u) t = retired u t := by
  first | with_reducible rfl | (unfold retired; simp only [shaded]; done) | (unfold retired; simp only [shaded]; with_reducible rfl) | rfl | (unfold retired; simp only [shaded]; rfl)
@[shaded] theorem proceed_shade (u : Input (S s)) (t : Timer p₁) : proceed (shade c u) t = proceed u t := by
  first | with_reducible rfl | (unfold proceed; simp only [shaded]; done) | (unfold proceed; simp only [shaded]; with_reducible rfl) | rfl | (unfold proceed; simp only [shaded]; rfl)
@[shaded] theorem finish_shade (u : Input (S s)) (t : Timer p₁) : finish (shade c u) t = finish u t := by
  first | with_reducible rfl | (unfold finish; simp only [shaded]; done) | (unfold finish; simp only [shaded]; with_reducible rfl) | rfl | (unfold finish; simp only [shaded]; rfl)
@[shaded] theorem living_shade (u : Input (S s)) : living (shade c u)  = living u  := by
  first | with_reducible rfl | (unfold living; simp only [shaded]; done) | (unfold living; simp only [shaded]; with_reducible rfl) | rfl | (unfold living; simp only [shaded]; rfl)
@[shaded] theorem gOrder_shade (u : Input (S s)) (j : Bool) : gOrder (shade c u) j = gOrder u j := by
  first | with_reducible rfl | (unfold gOrder; simp only [shaded]; done) | (unfold gOrder; simp only [shaded]; with_reducible rfl) | rfl | (unfold gOrder; simp only [shaded]; rfl)
@[shaded] theorem growClaim_shade (u : Input (S s)) (j : Bool) : growClaim (shade c u) j = growClaim u j := by
  first | with_reducible rfl | (unfold growClaim; simp only [shaded]; done) | (unfold growClaim; simp only [shaded]; with_reducible rfl) | rfl | (unfold growClaim; simp only [shaded]; rfl)
@[shaded] theorem growHeld_shade (u : Input (S s)) : growHeld (shade c u)  = growHeld u  := by
  first | with_reducible rfl | (unfold growHeld; simp only [shaded]; done) | (unfold growHeld; simp only [shaded]; with_reducible rfl) | rfl | (unfold growHeld; simp only [shaded]; rfl)
@[shaded] theorem waiting_shade (u : Input (S s)) : waiting (shade c u)  = waiting u  := by
  first | with_reducible rfl | (unfold waiting; simp only [shaded]; done) | (unfold waiting; simp only [shaded]; with_reducible rfl) | rfl | (unfold waiting; simp only [shaded]; rfl)
@[shaded] theorem germStart_shade (u : Input (S s)) : germStart (shade c u)  = germStart u  := by
  first | with_reducible rfl | (unfold germStart; simp only [shaded]; done) | (unfold germStart; simp only [shaded]; with_reducible rfl) | rfl | (unfold germStart; simp only [shaded]; rfl)
@[shaded] theorem clears_shade (u : Input (S s)) : clears (shade c u)  = clears u  := by
  first | with_reducible rfl | (unfold clears; simp only [shaded]; done) | (unfold clears; simp only [shaded]; with_reducible rfl) | rfl | (unfold clears; simp only [shaded]; rfl)
theorem side_shade (i : Input (S s)) (j : Bool) (h : i.adjacent j = true) : (shade c i).side j = i.side j := shade_side c (fun _ => rfl) i j h
@[shaded] theorem receive_shade (i : Input (S s)) (j : Bool) (k : Kind) (e : Edit s) : receive (shade c i) j k e = receive i j k e := by
  by_cases h : i.adjacent j = true
  · have base (w : Input (S s)) : receive w j k e = receive ⟨w.center,fun _ => w.side j,w.adjacent⟩ j k e := rfl
    rw [base (shade c i),base i,side_shade c i j h]
    rfl
  unfold receive
  rw [ite_eq_right (show ¬(shade c i).adjacent j = true from h),ite_eq_right h]
@[shaded] theorem take_shade (i : Input (S s)) (j : Bool) (a : Seventeen.offer (read (shade c i)) j) (b : Seventeen.offer (read i) j) :
    takeMember (shade c i) j a = takeMember i j b := by
  by_cases h : i.adjacent j = true
  · have e : installed (shade c i) j a = installed i j b := by
      have e₁ : (cells (shade c i)).side j = (cells i).side j := shade_side c (fun _ => rfl) (cells i) j h
      have e₂ : (read (shade c i)).side j = (read i).side j := shade_side c (fun _ => rfl) (read i) j h
      have e₃ : slot (shade c i) j = slot i j := rfl
      unfold installed memberAddr
      congr 1
      refine Subtype.ext ?_
      change animate (cells i).center ((cells (shade c i)).side j) _ _ = _
      rw [e₁]
      rfl
    unfold takeMember
    rw [e]
    rfl
  unfold takeMember
  rw [ite_eq_right (show ¬(shade c i).adjacent j = true from h),ite_eq_right h]
  rfl
@[shaded] theorem prefer_shade (i : Input (S s)) (e : other (shade c i) = other i) : prefer (shade c i) = prefer i := by
  unfold prefer
  exact dite_congr (offer_shade c (read i) _) (fun _ => take_shade c i _ _ _) fun _ =>
    dite_congr (offer_shade c (read i) _) (fun _ => take_shade c i _ _ _) fun _ => e

@[shaded] theorem plainOther_shade (u : Input (S s)) : plainOther (shade c u)  = plainOther u  := by
  first | with_reducible rfl | (unfold plainOther; simp only [shaded]; done) | (unfold plainOther; simp only [shaded]; with_reducible rfl) | rfl | (unfold plainOther; simp only [shaded]; rfl)
@[shaded] theorem growYield_shade (u : Input (S s)) (j : Bool) (e : Edit s) : growYield (shade c u) j e = growYield u j e := by
  first | with_reducible rfl | (unfold growYield; simp only [shaded]; done) | (unfold growYield; simp only [shaded]; with_reducible rfl) | rfl | (unfold growYield; simp only [shaded]; rfl)
@[shaded] theorem other_shade (u : Input (S s)) : other (shade c u)  = other u  := by
  first | with_reducible rfl | (unfold other; simp only [shaded]; done) | (unfold other; simp only [shaded]; with_reducible rfl) | rfl | (unfold other; simp only [shaded]; rfl)
@[shaded] theorem strange_shade (u : Input (S s)) : strange (shade c u) = strange u := by
  first | with_reducible rfl | (unfold strange; simp only [shaded]; done) | (unfold strange; simp only [shaded]; with_reducible rfl) | rfl | (unfold strange; simp only [shaded]; rfl)
@[shaded] theorem dormant_shade (i : Input (S s)) : dormant (shade c i) = dormant i := by
  have p := prefer_shade c i (other_shade c i)
  unfold dormant
  rw [p]
  simp only [shaded]

@[shaded] theorem commit_shade (i : Input (S s)) (e : Edit s) : commit (shade c i) e = commit i e := by
  unfold commit
  split
  · rfl
  have c₁ : continuing (shade c i) e = continuing i e := rfl
  have c₂ : slowStep (shade c i) = slowStep i := by unfold slowStep; simp only [shaded]
  have c₃ : writeCore (shade c i) e.core = writeCore i e.core := by
    have f : onFace (shade c i) = onFace i := funext fun j => onFace_shade c i j
    refine Subtype.ext ?_
    unfold writeCore
    simp only [shaded,f]
    rfl
  have c₄ : approve (shade c i) e = approve i e := by
    funext j
    unfold approve
    simp only [shaded,c₁]
  have f₁ : depthStep (shade c i) = depthStep i := funext fun j => depthStep_shade c i j
  have f₂ : watchStep (shade c i) = watchStep i := funext fun j => watchStep_shade c i j
  have f₃ : wishStep (shade c i) = wishStep i := funext fun j => wishStep_shade c i j
  have f₄ : requestsStep (shade c i) = requestsStep i := funext fun j => requestsStep_shade c i j
  have f₅ : growTick (shade c i) = growTick i := funext fun j => funext fun g => growTick_shade c i j g
  have f₆ : fieldCount (shade c i) doomTrack = fieldCount i doomTrack := funext fun j => count_doom c i j
  have f₇ : Lantern.lane (shade c i) = Lantern.lane i := funext fun m => funext fun n => lane_shade c i m n
  have f₈ : endsStep (shade c i) = endsStep i := funext fun j => endsStep_shade c i j
  have f₉ : birthEnds (shade c i) e = birthEnds i e := by
    funext j
    by_cases k : i.adjacent j = true
    · have h : heir (shade c i) e j ↔ heir i e j := by
        unfold heir
        rw [side_shade c i j k]
        rfl
      unfold birthEnds
      rw [side_shade c i j k]
      exact if_congr h rfl rfl
    rw [birthEnds_own _ _ _ (fun h : heir (shade c i) e j => k h.2.1),birthEnds_own _ _ _ (fun h => k h.2.1)]
  unfold assembled
  simp only [shaded,c₁,c₂,c₃,c₄,f₁,f₂,f₃,f₄,f₅,f₆,f₇,f₈,f₉]

/-- **The control step of a cell does not read the color of a side without contact.** -/
theorem update_shade (i : Input (S s)) (l : i.center.2.kind ≠ .vac) : update (shade c i) = update i := by
  have e : change (shade c i) = change i := by
    unfold change
    rw [ite_eq_right l,ite_eq_right (show (shade c i).center.2.kind ≠ .vac from l)]
    simp only [shaded]
  unfold update
  rw [e,commit_shade]

/-- A masked side is the blank or the old one. -/
theorem step_shade (i : Input (S s)) (l : i.center.2.kind ≠ .vac) : step s (shade c i) = step s i := by
  have e : shade c (masked (shade c i)) = shade c (masked i) := by
    unfold masked shade
    congr 1
    funext j
    by_cases k : (i.side j).2.kind.live
    · have k' : (Hued.dye (if i.adjacent j then Hued.hue (i.side j) else c) (i.side j)).2.kind.live := k
      simp only [k,k',l,ne_eq,not_false_eq_true,and_self,ite_true]
      by_cases h : i.adjacent j = true
      · rw [ite_eq_left h]; rfl
      · rw [ite_eq_right h,ite_eq_right h]; rfl
    have k' : ¬(Hued.dye (if i.adjacent j then Hued.hue (i.side j) else c) (i.side j)).2.kind.live := k
    simp only [k,k',and_false,ite_false]
  have a := update_shade c (masked (shade c i)) l
  rw [e,update_shade c (masked i) l] at a
  exact a.symm

/-- The same, for sides shown in any colors which are right at the contacts. -/
theorem step_colors {i k : Input (S s)} (l : i.center.2.kind ≠ .vac) (e : shade c k = shade c i) : step s k = step s i := by
  have m : (shade c k).center = (shade c i).center := by rw [e]
  change k.center = i.center at m
  rw [← step_shade c k (by rw [m]; exact l),e,step_shade c i l]

#print axioms step_shade

end
end
end Gacs.Paper.Control
