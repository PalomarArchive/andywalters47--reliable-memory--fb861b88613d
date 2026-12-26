module

public import Gacs.Paper.Control.Record
public import Gacs.Paper.S14.Arm

/-! Every guard in this module is executed on the three inputs to the control transition, including the quantifiers over the two directions. These instances replace classical branching at the interface to existing proofs. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level}

scoped instance test_innerAddr (s : Level) (z : ℤ) : Decidable (innerAddr s z) := by
  unfold innerAddr
  infer_instance

scoped instance test_cut (s : Level) (a : ℕ) : Decidable (cut s a) := by
  unfold cut
  infer_instance

scoped instance test_kindExtension (k : Kind) (j : Bool) : Decidable (Kind.extension k j) := by
  unfold Kind.extension
  infer_instance

scoped instance test_extension (s : Level) (a : ℕ) : Decidable (extension s a) := by
  unfold extension
  infer_instance

scoped instance test_growth (s : Level) (a : ℕ) : Decidable (growth s a) := by
  unfold growth
  infer_instance

scoped instance test_germExpansion (s : Level) (a : ℕ) : Decidable (germExpansion s a) := by
  unfold germExpansion
  infer_instance

scoped instance test_endCell (j : Bool) (t : Head s) : Decidable (endCell j t) := by
  unfold endCell
  infer_instance

scoped instance test_expanding (t : Head s) : Decidable (expanding t) := by
  unfold expanding
  infer_instance

scoped instance test_outward (x : Cell s) (j : Bool) : Decidable (outward x j) := by
  unfold outward
  infer_instance

scoped instance test_gGrowing (x : Cell s) : Decidable (gGrowing x) := by
  unfold gGrowing
  infer_instance

scoped instance test_ahead (x : Cell s) (y : Cell s) : Decidable (ahead x y) := by
  unfold ahead
  infer_instance

scoped instance test_layer (x : Cell s) (y : Cell s) : Decidable (layer x y) := by
  unfold layer
  infer_instance

scoped instance test_cutPair (x : Cell s) (y : Cell s) : Decidable (cutPair x y) := by
  unfold cutPair
  infer_instance

scoped instance test_common (x : Cell s) (y : Cell s) : Decidable (common x y) := by
  unfold common
  infer_instance

scoped instance test_straddle (x : Cell s) (y : Cell s) : Decidable (straddle x y) := by
  unfold straddle
  infer_instance

scoped instance test_consistentTime (x : Cell s) (y : Cell s) : Decidable (consistentTime x y) := by
  unfold consistentTime
  infer_instance

scoped instance test_growthLink (x : Cell s) (y : Cell s) (j : Bool) : Decidable (growthLink x y j) := by
  unfold growthLink
  infer_instance

scoped instance test_sameWork (x : Cell s) (y : Cell s) (j : Bool) : Decidable (sameWork x y j) := by
  unfold sameWork
  infer_instance

scoped instance test_splitWork (x : Cell s) (y : Cell s) (j : Bool) : Decidable (splitWork x y j) := by
  exact decidable_of_iff (index y.toHead = index x.toHead + sign j ∧ straddle x y ∧
    ¬(x.kind = .germ ∧ y.kind = .member ∧ cutPair x y) ∧
    ¬(y.kind = .germ ∧ x.kind = .member ∧ cutPair y x))
      ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.1,h.2,h.3,h.4⟩⟩

scoped instance test_gAgree (x : Cell s) (y : Cell s) : Decidable (gAgree x y) := by
  unfold gAgree
  infer_instance

scoped instance test_fit (j : Bool) (g : Bool) (i : Bool) : Decidable (fit j g i) := by
  unfold fit
  infer_instance

scoped instance test_siblings (x : Cell s) (y : Cell s) (j : Bool) : Decidable (siblings x y j) := by
  unfold siblings
  infer_instance

scoped instance test_legitimate (x : Cell s) (j : Bool) : Decidable (legitimate x j) := by
  unfold legitimate
  infer_instance

scoped instance test_paired (v : Input (Cell s)) (j : Bool) : Decidable (paired v j) := by
  unfold paired
  infer_instance

scoped instance test_exposed (v : Input (Cell s)) (j : Bool) : Decidable (exposed v j) := by
  unfold exposed
  infer_instance

scoped instance test_towards (j : Bool) (x : Cell s) : Decidable (towards j x) := by
  unfold towards
  infer_instance

scoped instance test_directionOK (j : Bool) (x : Cell s) : Decidable (directionOK j x) := by
  unfold directionOK
  infer_instance

scoped instance test_canGive (r : Repair s) (j : Bool) : Decidable (canGive r j) := by
  unfold canGive
  infer_instance

scoped instance test_memberWish (u : Input (Repair s)) (j : Bool) : Decidable (memberWish u j) := by
  unfold memberWish
  infer_instance

scoped instance test_supportsAt (v : Input (Cell s)) (j : Bool) : Decidable (supportsAt v j) := by
  unfold supportsAt
  infer_instance

scoped instance test_protectedNow (x : Cell s) (j : Bool) : Decidable (protectedNow x j) := by
  unfold protectedNow
  infer_instance

scoped instance test_purgeAt (v : Input (Cell s)) (d : Bool → Depth) : Decidable (purgeAt v d) := by
  unfold purgeAt
  infer_instance

scoped instance test_observesRear (u : Input (Repair s)) (i : Bool) : Decidable (observesRear u i) := by
  unfold observesRear
  infer_instance

scoped instance test_lendsDepth (u : Input (Repair s)) (i : Bool) : Decidable (lendsDepth u i) := by
  unfold lendsDepth
  infer_instance

scoped instance test_anyExposed (u : Input (Repair s)) : Decidable (anyExposed u) := by
  unfold anyExposed
  infer_instance

scoped instance test_endPort (x : Repair s) (j : Bool) : Decidable (Fourteen.endPort x j) := by
  unfold Fourteen.endPort
  infer_instance

scoped instance test_higher (u : Input (Repair s)) : Decidable (Fourteen.higher u) := by
  unfold Fourteen.higher
  infer_instance

scoped instance test_higherLive (u : Input (Repair s)) : Decidable (Gap15.higherLive u) := by
  unfold Gap15.higherLive
  infer_instance

scoped instance test_unsettled (u : Input (Repair s)) : Decidable (Gap15.unsettled u) := by
  unfold Gap15.unsettled
  infer_instance

scoped instance test_quickMark (u : Input (Repair s)) (w : Counter Gap15.markDelay) :
    Decidable (Gap15.quickMark u w) := by
  unfold Gap15.quickMark
  infer_instance

scoped instance test_slowMark (u : Input (Repair s)) (w : Counter Gap15.markDelay) :
    Decidable (Gap15.slowMark u w) := by
  unfold Gap15.slowMark
  infer_instance

scoped instance test_exhausted (r : Repair s) : Decidable (Gap15.exhausted r) := by
  unfold Gap15.exhausted
  infer_instance

scoped instance test_decayCall (u : Input (Repair s)) : Decidable (decayCall u) := by
  unfold decayCall
  infer_instance

scoped instance test_issue (o : Input (Actor s)) (j : Bool) : Decidable (issue o j) := by
  unfold Fourteen.issue
  infer_instance

scoped instance test_requested (o : Input (Actor s)) : Decidable (requested o) := by
  unfold requested
  infer_instance

scoped instance test_isolated (o : Input (Actor s)) : Decidable (isolated o) := by
  unfold Fourteen.isolated
  infer_instance

scoped instance test_birth (o : Input (Actor s)) : Decidable (birth o) := by
  unfold birth
  infer_instance

scoped instance test_permit (o : Input (Actor s)) (j : Bool) : Decidable (permit o j) := by
  unfold permit
  infer_instance

scoped instance test_stronger (j : Bool) (a b : Kind) : Decidable (stronger j a b) := by
  unfold stronger
  infer_instance

scoped instance test_nonGermLess (o : Input (Actor s)) (j : Bool) : Decidable (nonGermLess o j) := by
  unfold nonGermLess
  infer_instance

scoped instance test_barred (u : Input (Repair s)) (j : Bool) : Decidable (barred u j) := by
  unfold barred
  infer_instance

scoped instance test_offer (u : Input (Repair s)) (j : Bool) : Decidable (offer u j) := by
  unfold Seventeen.offer
  infer_instance

scoped instance test_interior (o : Input (Actor s)) (j : Bool) : Decidable (interior o j) := by
  unfold Fourteen.interior
  infer_instance

scoped instance test_advancing (o : Input (Actor s)) (j : Bool) : Decidable (advancing o j) := by
  unfold advancing
  infer_instance

scoped instance outerTest (x : Actor s) (j : Bool) : Decidable (firstOuter x j) := by
  unfold firstOuter
  infer_instance

scoped instance armSupportTest (u : Input (Actor s)) (j : Bool) : Decidable (armSupport u j) := by
  unfold armSupport
  infer_instance

scoped instance armScore (u : Input (Actor s)) (j : Bool) : Decidable (armLess u j) := by
  unfold armLess
  infer_instance

scoped instance channelEnd (x : Actor s) (j : Bool) : Decidable (channelLimit x j) := by
  unfold channelLimit
  infer_instance

scoped instance armProposal (u : Input (Actor s)) (j g : Bool) :
    Decidable (canOffer u j g) := by
  unfold canOffer
  infer_instance

scoped instance test_receiving (o : Input (Actor s)) (j : Bool) (g : Bool) : Decidable (Gap15.receiving o j g) := by
  unfold Gap15.receiving
  infer_instance

scoped instance test_compatible (x : Cell s) (j : Bool) (k : Kind) : Decidable (compatible x j k) := by
  unfold Fourteen.compatible
  infer_instance

scoped instance test_EndPermit (x y : Cell s) (j : Bool) : Decidable (EndPermit x y j) := by
  unfold EndPermit
  infer_instance

scoped instance test_mayMarch (v : Input (Cell s)) : Decidable (mayMarch v) := by
  unfold mayMarch
  infer_instance

scoped instance test_running (f : Pin) : Decidable (running f) := by
  unfold running
  infer_instance

scoped instance test_points (f : Pin) (j : Bool) : Decidable (points f j) := by
  unfold points
  infer_instance

scoped instance test_receives (v : Input (Cell s)) (j : Bool) : Decidable (receives v j) := by
  unfold receives
  infer_instance

scoped instance test_leftNearer (v : Input (Cell s)) : Decidable (leftNearer v) := by
  unfold leftNearer
  infer_instance

scoped instance test_discrepancy (v : Input (Cell s)) (j : Bool) : Decidable (discrepancy v j) := by
  unfold discrepancy
  infer_instance

scoped instance test_blindPulse (p : Input (Marked s)) (j : Bool) : Decidable (blindPulse p j) := by
  unfold blindPulse
  infer_instance

scoped instance test_regularMember (x : Cell s) : Decidable (regularMember x) := by
  unfold regularMember
  infer_instance

scoped instance test_agreesAt (m : Marked s) (n : Marked s) : Decidable (agreesAt m n) := by
  unfold agreesAt
  infer_instance

scoped instance test_matched (x y : Cell s) (j : Bool) : Decidable (Matched x y j) :=
  decidable_of_iff
    (regularMember x ∧ regularMember y ∧ y.addr.val = x.addr.val + sign j ∧ x.color = y.color)
    ⟨fun a => ⟨a.1,a.2.1,a.2.2.1,a.2.2.2⟩,fun a => ⟨a.this,a.that,a.next,a.fit⟩⟩

scoped instance test_listens (p : Input (Marked s)) (d : Bool → Depth) (j : Bool) : Decidable (listens p d j) := by
  unfold listens
  infer_instance

scoped instance test_moves (p : Input (Marked s)) (d : Bool → Depth) : Decidable (Seventeen.moves p d) := by
  unfold Seventeen.moves
  infer_instance

end
end Gacs.Paper.Control
