module

public import Mine.TracesTally
public import Mine.Rest
public import Mine.ShoreMouth

/-! One set of facts, `TideFacts` of the scar's own band, for every strike at least 45 pitches from both ends. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section

/-- The three facts of the tide, for the scar's own band, for every strike at least 45 pitches from both ends. -/
def BandTide : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      ¬e.nearEdge → ¬e.lit v → ∀ r', e.Band r' → TideFacts e r' v a

/-- `NearLate` for the strikes that touch pitches 22 to 44 from an end and none closer. -/
def NearStripLate : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → e.nearEdge → ¬e.lit v →
      offEnds e → ∃ r', e.Shoal r' ∧ e.planted r' a (j.warmEnd (slot j v 25) r') ∧ ∃ G, e.LateBlame r' v G

/-- Away from the ends the scar's band has its 130 pitches of margin. -/
theorem band_margin {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    (tip : ¬nearTipL e) {r' : Rims j.s} (band : e.Band r') : 130 ≤ r'.L ∧ r'.R+130 ≤ j.s.Q := by
  have gap := band.gap
  have h := band.h
  constructor
  · by_contra! o
    exact tip ⟨r'.L,by omega,band.first,.inl (by omega)⟩
  by_contra! o
  exact tip ⟨r'.R-1,by omega,band.last,.inr (by omega)⟩

/-- Off the last 45 pitches the three facts give a still slot between slot 1 and slot 26. -/
theorem still_of_band {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (init : j.startBirth)
    {e : j.RecoveryWindow} {i v a b r} (rem : e.Remaining i v a b r) {r' : Rims j.s} (shape : e.Lane r')
    (facts : TideFacts e r' v a) : ∃ n, 1 ≤ n ∧ n ≤ 26 ∧ e.Still r' a v n :=
  rem.toUrgent.still_of_tied (Stage.paid (Assembly.receiver.room g) j) init
    (le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)) shape
    facts.stands facts.dry facts.tied

/-- The still window of a strike near an end. -/
theorem near_still_of_tide (work : BandTide) (strip : NearStripLate) : NearStill := by
  intro g j init e req i v a b r rem tip dark off
  by_cases edge : e.nearEdge
  · obtain ⟨r',shape,out,G,blame⟩ := strip g j init e req rem edge dark off
    obtain ⟨c,hc,still⟩ := still_of_stretch (m:=3) shape.pos shape.top out blame.quiet
    exact ⟨r',shape,3+c,by omega,by omega,still⟩
  obtain ⟨r',band⟩ := locate_band rem.hitSite edge
  have shape : e.Lane r' := ⟨band.l,band.h,band.cover⟩
  obtain ⟨n,one,small,still⟩ := still_of_band init rem shape (work g j init e req rem edge dark r' band)
  exact ⟨r',⟨by have := band.l; omega,by have := band.h; omega,band.cover⟩,n,one,by omega,still⟩

/-- A strike away from the ends, from the same facts. -/
theorem lit_of_band (work : BandTide) {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
    (init : j.startBirth) {e : j.RecoveryWindow} (req : need e) {i v a b r} (rem : e.Remaining i v a b r)
    (tip : ¬nearTipL e) : e.lit v := by
  by_contra dark
  have edge : ¬e.nearEdge := fun ⟨k,on,bad,far⟩ => tip ⟨k,on,bad,by omega⟩
  obtain ⟨r',band⟩ := locate_band rem.hitSite edge
  have shape : e.Lane r' := ⟨band.l,band.h,band.cover⟩
  have m := band_margin tip band
  exact dark (lit_of_tide init req rem tip shape m.1 m.2 (work g j init e req rem edge dark r' band))

/-- relight with one input for every strike at least 45 pitches from both ends. -/
theorem actual_of_band_tide (work : BandTide) (strip : NearStripLate) (b : NearBandLate) (b' : NearEndLee)
    (c : NearGaps) (d : NearEndSeams) : actualOn ‹_› := by
  have near : NearTipL := near_tip_of_clocks (near_held_of (near_still_of_tide work strip)
    (near_edge_slots_of_calm b (near_end_calm_of_lee b'))) (near_clocks_of_gaps c) d
  intro g j init e req i v a b r rem _ _ _ _ _
  by_cases tip : nearTipL e
  · exact near g j init e req rem tip
  exact lit_of_band work init req rem tip

/-- The scar's band at least 45 pitches from both ends stands to the end of slot 27, from `liveFaces` alone. -/
theorem band_stands_shore {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (init : j.startBirth)
    {e : j.RecoveryWindow} {i v a b r} (rem : e.Remaining i v a b r) {r' : Rims j.s} (band : e.Band r')
    (live : e.liveFaces r' a (lastDate j v)) : e.planted r' a (lastDate j v) := by
  have large := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have paid := Stage.paid (Assembly.receiver.room g) j
  exact rem.toUrgent.planted_shore paid ⟨band.l,band.h,band.cover⟩ band.gap
    (rem.toUrgent.late_start paid init large) (Stage.settled_width j large) live (last_date j v)

/-- `BandTide` with `stands` reduced to the refills beside the two lips. -/
def BandLive : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      ¬e.nearEdge → ¬e.lit v → ∀ r', e.Band r' → e.liveFaces r' a (lastDate j v) ∧
        (e.planted r' a (lastDate j v) → e.settledDry r' (dawn j v) (dusk j v) ∧ e.Tied r' v)

theorem band_tide_of_live (h : BandLive) : BandTide := by
  intro g j init e req i v a b r rem edge dark r' band
  obtain ⟨live,rest⟩ := h g j init e req rem edge dark r' band
  have out := band_stands_shore init rem band live
  exact ⟨out,(rest out).1,(rest out).2⟩
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.band_tide_of_live
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_band_tide
