module

public import Mine.ShoreDoom
public import Mine.ShoreTide
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! Every strike that keeps 22 pitches from both ends, from two facts about the scar's own interval: its outside
stands to the end of slot 27 and its losses are tied to original members. The third fact, `settledDry`, is proved,
within 130 pitches of an end from `EndDuel`. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section

/-- The scar's own interval, 22 pitches or more from both ends. -/
structure Inlet {p : Design} {d : ℝ} {j : Stage p d} (e : j.RecoveryWindow) (r : Rims j.s) : Prop where
  bay : e.Bay r
  gap : r.L < r.R
  first : e.scar r.L
  last : e.scar (r.R-1)

theorem locate_inlet {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    (active : ∃ k < j.s.Q, e.scar k) (off : offEnds e) : ∃ r, Inlet e r := by
  let hits := (Finset.range j.s.Q).filter e.scar
  obtain ⟨n,on,hit⟩ := active
  have ne : hits.Nonempty := ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr on,hit⟩⟩
  let l := hits.min' ne
  let h := hits.max' ne
  have low : l ∈ hits := hits.min'_mem ne
  have high : h ∈ hits := hits.max'_mem ne
  obtain ⟨onL,start⟩ := Finset.mem_filter.mp low
  obtain ⟨onH,last⟩ := Finset.mem_filter.mp high
  have left := (off l (Finset.mem_range.mp onL) start).1
  have right := (off h (Finset.mem_range.mp onH) last).2
  have gap : l ≤ h := Finset.min'_le _ _ high
  have limit : h < l+delta := e.scar_span start last
  let r : Rims j.s := ⟨l,h+1,by omega,by omega,by omega,fun _ _ => by omega⟩
  refine ⟨r,⟨left,by dsimp [r]; omega,?_⟩,Nat.lt_succ_of_le gap,start,last⟩
  have band (z : ℕ) (ok : z < j.s.Q) (p : e.scar z) : l ≤ z ∧ z ≤ h := by
    have w : z ∈ hits := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ok,p⟩
    exact ⟨Finset.min'_le _ _ w,Finset.le_max' _ _ w⟩
  intro k valid out
  change k < l ∨ h+1 ≤ k at out
  refine ⟨valid,fun z => by have := band k valid z; omega,?_⟩
  by_cases mid : Stage.inside j.s k delta
  · exact .inr mid
  left
  unfold Stage.inside delta at mid
  refine ⟨valid,?_,?_⟩
  · intro z m sm h₀
    have := band m (by omega) h₀
    unfold center at z
    omega
  intro z m mq km h₀
  have := band m mq h₀
  unfold center at z
  omega

/-- What is left for strikes 22 pitches or more from both ends: around the scar's own interval the outside stands to
the end of slot 27, and then every loss is tied to that of an original member. -/
def BayTied : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      offEnds e → ¬e.lit v → ∀ r', Inlet e r' →
        e.planted r' a (lastDate j v) ∧ (e.planted r' a (lastDate j v) → e.Tied r' v)

theorem still_of_bay (duel : EndDuel) (work : BayTied) {g : Goal}
    {j : Stage (Assembly.receiver.design g) g.val} (init : j.startBirth) {e : j.RecoveryWindow} (req : need e)
    {i v a b r} (rem : e.Remaining i v a b r) (off : offEnds e) (dark : ¬e.lit v) {r' : Rims j.s}
    (shape : Inlet e r') : ∃ n, 1 ≤ n ∧ n ≤ 26 ∧ e.Still r' a v n := by
  have large := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have paid := Stage.paid (Assembly.receiver.room g) j
  obtain ⟨out,tied⟩ := work g j init e req rem off dark r' shape
  have dl : dusk j v ≤ lastDate j v := (dusk_last j v) ▸ le_self_add
  exact rem.toUrgent.bay_still_of_tied paid init large shape.bay out
    (rem.toUrgent.bay_settled_dry duel paid init large shape.bay shape.gap
      (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
      (fun k o z y => out k o z ⟨y.1,y.2.trans dl⟩) dark) (tied out)

theorem near_still_of_bay (duel : EndDuel) (work : BayTied) : NearStill := by
  intro g j init e req i v a b r rem _ dark off
  obtain ⟨r',shape⟩ := locate_inlet rem.hitSite off
  obtain ⟨n,one,small,still⟩ := still_of_bay duel work init req rem off dark shape
  exact ⟨r',shape.bay.shoal,n,one,by omega,still⟩

/-- Away from the ends `EndDuel` is not used. -/
theorem tied_of_bay (work : BayTied) : TiedInput := by
  intro g j init e req i v a b r rem tip dark
  have off : offEnds e := fun k on bad => by
    by_contra! o
    exact tip ⟨k,on,bad,by omega⟩
  obtain ⟨r',shape⟩ := locate_inlet rem.hitSite off
  have gap := shape.gap
  have h := shape.bay.h
  have l : 130 ≤ r'.L := by
    by_contra! o
    exact tip ⟨r'.L,by omega,shape.first,.inl (by omega)⟩
  have hr : r'.R+130 ≤ j.s.Q := by
    by_contra! o
    exact tip ⟨r'.R-1,by omega,shape.last,.inr (by omega)⟩
  obtain ⟨out,tied⟩ := work g j init e req rem off dark r' shape
  exact ⟨r',⟨by omega,by omega,shape.bay.cover⟩,l,hr,out,tied out⟩

/-- relight from one input for every strike 22 pitches or more from both ends, one statement about clocks near an
end, and the four parts for strikes and seams at the ends. -/
theorem actual_of_bay (work : BayTied) (duel : EndDuel) (b : NearBandLate) (b' : NearEndLee)
    (c : NearGaps) (d : NearEndSeams) : actualOn ‹_› :=
  actual_of_tied (tied_of_bay work) (near_tip_of_clocks (near_held_of (near_still_of_bay duel work)
    (near_edge_slots_of_calm b (near_end_calm_of_lee b'))) (near_clocks_of_gaps c) d)
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_bay
