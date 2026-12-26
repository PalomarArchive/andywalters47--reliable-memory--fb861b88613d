module

public import Gacs.Paper.Frontier.WorkBandAllJobsRetire
public import Fork21.Pin
public import Fork21.Back
public import Renewal21.Continuity

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Damage
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open Stage WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 6000

variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {s : Level}
    {a b c d h l p q r t u v w z : Time} {m n i k : ℕ} {e : j.New}


open SelfOrg Gacs.Paper.Uniform

def Preclear (j : MachineStage g) (o : ℤ) (c t : Time) :=
  ∀ y, j.reach o y → ∀ q, c < q+6*j.s.high → q ≤ t+3*j.s.high → j.h y q ∉ j.L.L.bad

theorem Preclear.dry (paid : Preclear j o c t) (date : l+2*j.s.high = c)
    (endAt : u ≤ t) : j.clearBand o l u := by
  intro y on q lo hi
  refine paid y on q ?_ (hi.trans (add_le_add_left endAt _))
  have pos := positive j.s
  rify at date pos lo ⊢
  linarith only [date,pos,lo]

/-- From a settled capture only the lower tests at l and later are
needed. The guard itself can reach before that initial member row. -/
theorem Preclear.strip (paid : Preclear j o c t) (date : l+2*j.s.high = c)
    (stamp : captures j.r j.h o c) (endAt : u ≤ t)
    (before : ∀ z ∈ Set.Ico l u, j.belowAt o (j.s.Q/2) z) :
    j.BodyStrip o l u (j.s.Q/2) := by
  have small (b : Time) (lo : l ≤ b) (hi : b ≤ c) :=
    stamp.2.1 b hi (date.ge.trans (add_le_add_left lo _))
  have size := (stages j.s).1
  refine ⟨funds j,⟨by omega,by omega⟩,paid.dry date endAt,?_,
    fun b date₀ cold => (small b date₀.1 (cold.le.trans date.le)).1,before⟩
  have mem := (small l le_rfl (le_self_add.trans date.le)).1
  intro k on b range
  apply Fourteen.cover
  rintro q lo hi ⟨y,loc,bad⟩
  have early : c < q+6*j.s.high := by
    change b < q+4*j.s.high at lo
    have first := range.1
    rify at date first lo ⊢
    linarith only [date,first,lo]
  exact paid y (j.within_arm (j.row_resident mem on) loc) q early
    (hi.trans (add_le_add_left (range.2.trans endAt) _)) bad

/-- If the same colony has actually disappeared by t, the first
high on the intervening strip is a unanimous retirement. No future
conversion ban is needed. -/
theorem Preclear.retire (paid : Preclear j o c t)
    (last : LastStamp j o c v) (start : 4*j.s.high < c) (ct : c ≤ t) (tv : t ≤ v)
    (gone : ¬Nineteen.cohort j.r j.h o t) :
    ∃ l h, FirstHigh j o c l h ∧ h ≤ t := by
  have room := Assembly.receiver.room g
  have low : 2*j.s.high ≤ c :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le) start.le
  obtain ⟨l,eq⟩ := exists_add_of_le low
  rw [add_comm] at eq
  have date := eq.symm
  have prior : l ≤ c := le_self_add.trans date.le
  have small (u : Time) (lo : l ≤ u) (hi : u ≤ c) :=
    last.stamp.2.1 u hi (date.ge.trans (add_le_add_left lo _))
  have space := split_room j.s room
  have q := (stages j.s).1
  have early (u : Time) (lo : l ≤ u) (hi : u ≤ c) : j.openAge o (j.s.Q/2) u := by
    have bound := (small u lo hi).2
    change 4*(stateRow j.r j.h o u (j.s.Q/2)).age.val ≤ 3*j.s.Q at bound
    unfold openAge
    unfold newRange at space
    omega
  by_cases hit : ∃ z ∈ Set.Icc l t, ¬j.belowAt o (j.s.Q/2) z
  case neg =>
    push Not at hit
    have run := paid.strip date last.stamp le_rfl (fun z h => hit z ⟨h.1,h.2.le⟩)
    exact (gone (run.rows t ⟨prior.trans ct,le_rfl⟩).cohort).elim
  obtain ⟨h,lh,ht,stop,before⟩ := j.find_high (early _ le_rfl prior) hit
  have next : c < h := lt_of_not_ge fun r => stop (early h lh.le r).early
  have run := paid.strip date last.stamp ht before
  have one : l+j.s.high ≤ c := by
    apply le_trans _ date.le
    rw [two_mul]
    exact add_le_add_right le_self_add _
  have time := one.trans next.le
  have lead := run.reached time (early _ le_self_add one) stop
  have size : 400000000 ≤ j.s.plan.R := le_trans (by decide) room
  have b : Stretch j o l h (j.s.Q/2) :=
    ⟨run.localize,size,(small l le_rfl prior).2.opening,time,stop⟩
  refine ⟨l,h,⟨date,next,before,stop,lead,b,?_⟩,ht⟩
  by_contra continues
  have unanimous := trueRetirement (Ribbon.receiver305 g) j b
  have up : j.undoomed o h := fun i on =>
    Bool.eq_false_iff.mpr (fun yes => unanimous (Doom.divide ⟨i,on,yes⟩ continues))
  rcases le_or_gt t (splitEnd j.s h) with short|late
  · have clear := paid.dry date le_rfl
    have clip : Caller.Clip j o l h t (j.s.Q/2) :=
      ⟨room,b.strip,lead,b.late,up,ht,.inl short,j.outer_rim clear,untilEnd b clear⟩
    exact gone (clip.alive t ⟨ht,le_rfl⟩).1
  obtain ⟨q,next₁,stop₁,cap⟩ := postCut b room lead (paid.dry date late.le) up
  exact last.final q (next.trans next₁) ((stop₁.trans_lt late).trans_le tv) cap

end
end Gacs.Paper.Frontier.Cradle.Glass.Damage
