module

public import Wait.Clean

/-! CLAUDE_1, 23 December 2026. §§17.5, 19.12, 20.2. A whole row in Growing, with at most one strike in
the waiting period and none right beside the row's date. Every column away from the strike carries its
word from that row to the next capture, wherever the strike is. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage
open Stage.Doom
open Spine Spine.Passage.Chain
open Cradle.Glass.Onset (fullHeat bulk grid heated)
variable {oY : ℤ} {oA oV : Time}
variable {g : Goal} {j : MachineStage g} {o X : ℤ} {a b c t u w d₀ w₀ E₀ : Time} {i k M : ℕ}

/-- A hot whole row on which one clean column has just started over is far from both ends. -/
theorem far_of_rest (ed : Phase.Flank.Side j o true i a w) (floor : a+20000000000*j.s.high ≤ (M:Time))
    (late : j.s.growing ≤ posAge j (pitch j o i) M) (on : i < j.s.Q)
    {A : Time} (MA : (M:Time) ≤ A) (Aw : A ≤ w) (near : A ≤ (M:Time)+14*length j.s)
    (row : cohort j.r j.h o A) (heat : hot j o A) : Far j o A := by
  have wide := Debit.broadWidth j
  have big := large j
  have grow : j.s.growing + 13*j.s.Q = j.s.U := by unfold Level.U Level.stop; omega
  have young := rest ed floor late MA Aw near
  change j.s.growing ≤ posAge j (pitch j o i) A ∨ posAge j (pitch j o i) A ≤ _ at young
  have warm : fullHeat j o A := fun k ink =>
    ⟨Sprout.stamped row (bulk ink).site,by have := heat k (bulk ink).site; omega⟩
  have mem := one_period row warm
  have here := heat i on
  change _ ≤ min (posAge j (pitch j o i) A) (j.s.U-posAge j (pitch j o i) A) at here
  intro k ink
  have site := (bulk ink).site
  have one := pitch_distance (n:=j.s.Q) mem.2.1 on _ site (by omega) (by omega)
  change posAge j (pitch j o k) A ≤ posAge j (pitch j o i) A+_ at one
  exact ⟨Sprout.stamped row site,heat k site,by omega⟩

theorem column (init : j.startBirth) {q : j.RecoveryWindow} (H : Between j oY oA oV u w)
    (A : Away oY oV q u i) (row : members j.r j.h oY M) (Mw : (M:Time) ≤ w)
    (late : j.s.growing+j.s.Q ≤ (stateRow j.r j.h oY M (j.s.Q/2)).age.val)
    (long : u+8*length j.s ≤ (M:Time))
    (apart : ∀ X c, j.strike oY (leadIn j.s u) oV X c →
      c+30000000000*j.s.high ≤ (M:Time) ∨ (M:Time)+30*j.s.high ≤ c) :
    Caller.Protected (Ribbon.receiver305 g) j (Nineteen.place j.s oY i) M w ∧
      j.s.growing ≤ posAge j (pitch j oY i) M := by
  have wide := Debit.broadWidth j
  have big := large j
  have pos := Damage.positive j.s
  have half : 100000000000000000000000000000000*j.s.high ≤ halfRead j.s := by
    unfold halfRead
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast wide) zero_le
  have lenBig : 10000000000000000000*halfRead j.s = length j.s := rfl
  have grow : j.s.growing + 13*j.s.Q = j.s.U := by unfold Level.U Level.stop; omega
  have on : i < j.s.Q := by have := A.hi; omega
  have one := pitch_distance (n:=j.s.Q) row.2.1 on _ (by omega : j.s.Q/2 < j.s.Q) (by omega) (by omega)
  change (stateRow j.r j.h oY M (j.s.Q/2)).age.val ≤ posAge j (pitch j oY i) M+_ at one
  have top : j.s.growing ≤ posAge j (pitch j oY i) M := by omega
  have len : 1000*halfRead j.s ≤ length j.s := by
    rw [←lenBig]; exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have uM : u ≤ (M:Time) := le_self_add.trans long
  have Mv := Mw.trans H.stop
  have none (c : Time) (Mc : (M:Time) ≤ c+j.s.high) (cw : c < w) : ¬captures j.r j.h oY c :=
    H.none c (by rify at Mc long len half pos ⊢; linarith only [Mc,long,len,half,pos]) cw
  -- it is enough to have one clean patch and a bound on the date
  suffices need : ∃ a, a+20000000000*j.s.high ≤ (M:Time) ∧ Phase.Flank.Side j oY true i a w ∧
      w ≤ (M:Time)+14*length j.s by
    obtain ⟨a,floor,ed,near⟩ := need
    exact ⟨ed.keeps floor Mw le_rfl fun t dt => rest_idle (rest ed floor top dt.1 dt.2
      (dt.2.trans near)),top⟩
  have small {x : Time} (h : x ≤ 4*length j.s) : (M:Time)+x ≤ (M:Time)+14*length j.s :=
    add_le_add le_rfl (h.trans (mul_le_mul_of_nonneg_right (by norm_num) zero_le))
  by_cases strike : ∃ X c, j.strike oY (leadIn j.s u) oV X c ∧
      (M:Time) < c+10*halfRead j.s ∧ c ≤ w+3*j.s.high
  swap
  · -- dry from nine half reads before the row
    push Not at strike
    obtain ⟨d,dM⟩ := exists_add_of_le (show 9*halfRead j.s ≤ (M:Time) by
      rify at long len half pos ⊢; linarith only [long,len,half,pos,NNReal.coe_nonneg u])
    rw [add_comm] at dM
    have ud : u ≤ d := by rify at long len dM half pos ⊢; linarith only [long,len,dM,half,pos]
    have lead : leadIn j.s u ≤ u := tsub_le_self
    have dry : j.clearBand oY d w := by
      intro z reach t lo up bad
      have := strike z t ⟨reach,by rify at lead ud lo ⊢; linarith only [lead,ud,lo],
        up.trans (add_le_add_left H.stop _),bad⟩ (by
          rify at dM lo half pos ⊢; linarith only [dM,lo,half,pos])
      exact this.not_ge up
    obtain ⟨z,zt,near,rowz⟩ := linked_row H.link (t:=d+12*j.s.high+2*halfRead j.s)
      (ud.trans (le_self_add.trans le_self_add)) (by
        refine le_trans ?_ Mv
        rify at dM half pos ⊢; linarith only [dM,half,pos])
    have dz : d+12*j.s.high ≤ z := (lt_of_add_lt_add_right near).le
    have f := Strip.start init dry dz rowz H.link (ud.trans (le_self_add.trans dz)) H.stop H.last
    have early : z+57031*j.s.high+20000000000*j.s.high ≤ (M:Time) := by
      rify at zt dM half pos ⊢; linarith only [zt,dM,half,pos]
    have ed := f.patch A.lo A.hi true
    exact ⟨_,early,ed,(soon f early ed early top row none).trans (small le_rfl)⟩
  obtain ⟨X,c,hit,cM,cw⟩ := strike
  obtain ⟨b,bc⟩ := exists_add_of_le (show 19*j.s.high ≤ c by
    rify at cM long len half pos ⊢; linarith only [cM,long,len,half,pos,NNReal.coe_nonneg u])
  rw [add_comm] at bc
  have bw : b ≤ w := by rify at bc cw pos ⊢; linarith only [bc,cw,pos]
  have bv := bw.trans H.stop
  have before := dry_before H hit bc.symm bv
  have after := dry_after H hit w H.stop
  have bt : b ≤ c+19*j.s.high := by rw [bc,add_assoc]; exact le_self_add
  have tb : c+19*j.s.high ≤ b+100*j.s.high := by
    rify at bc pos ⊢; linarith only [bc,pos]
  have lead : leadIn j.s u+3*j.s.high = u := tsub_add_cancel_of_le H.cost
  have ub9 : u+9*j.s.high+2*halfRead j.s+6*length j.s ≤ b := by
    rify at cM bc long len half pos ⊢; linarith only [cM,bc,long,len,half,pos]
  obtain ⟨z₀,z₀t,z₀n,rowz⟩ := linked_row H.link (t:=u+9*j.s.high+2*halfRead j.s)
    (le_self_add.trans le_self_add) ((le_self_add.trans ub9).trans bv)
  have uz : u+9*j.s.high ≤ z₀ := (lt_of_add_lt_add_right z₀n).le
  have strip (T : Time) (Tb : T ≤ b) (r : cohort j.r j.h oY T) :
      Strip j oY (leadIn j.s u) (z₀+57031*j.s.high) T :=
    Strip.start init (fun z m x l r => before z m x l (r.trans (add_le_add_left Tb _))) (by
      rify at lead uz ⊢; linarith only [lead,uz]) rowz H.link (le_self_add.trans uz) (Tb.trans bv) r
  have warm₀ : leadIn j.s u+10*j.s.high ≤ z₀+57031*j.s.high := by
    rify at lead uz pos ⊢; linarith only [lead,uz,pos]
  have oa : leadIn j.s u+5*j.s.high ≤ z₀+57031*j.s.high := by
    rify at lead uz pos ⊢; linarith only [lead,uz,pos]
  have uw₀ : u ≤ z₀+57031*j.s.high := (le_self_add.trans uz).trans le_self_add
  have early₆ : z₀+57031*j.s.high+6*length j.s ≤ (M:Time) := by
    rify at z₀t long len half pos ⊢; linarith only [z₀t,long,len,half,pos]
  have early : z₀+57031*j.s.high+20000000000*j.s.high ≤ (M:Time) := by
    rify at early₆ len half pos ⊢; linarith only [early₆,len,half,pos]
  obtain ⟨E₀,Eb,bE,rowE⟩ := linked_row H.link (t:=b) (uw₀.trans (by
    rify at early₆ cM bc len half pos ⊢; linarith only [early₆,cM,bc,len,half,pos])) bv
  have f₀ := strip E₀ Eb rowE
  have room : z₀+57031*j.s.high+10*j.s.high ≤ E₀ := by
    rify at early₆ cM bc bE len half pos ⊢; linarith only [early₆,cM,bc,bE,len,half,pos]
  have ut : u ≤ c+19*j.s.high := (uw₀.trans (le_self_add.trans room)).trans (Eb.trans bt)
  have ed := patch_through init H hit A after bt tb oa room ut Eb bE rowE f₀.spent
  refine ⟨_,early,ed,?_⟩
  rcases apart X c hit with past|next
  · by_cases far : c+19*j.s.high+3*halfRead j.s ≤ w
    · have f := Strip.hit init H.band hit rowE (by
          rify at oa room pos ⊢; linarith only [oa,room,pos]) (Eb.trans bt) (by
          rify at tb bE half pos ⊢; linarith only [tb,bE,half,pos]) after
        (fun z h => H.link z ⟨h.1,h.2.trans H.stop⟩) ut H.stop far H.last
      have early' : c+19*j.s.high+200000*j.s.high+20000000000*j.s.high ≤ (M:Time) := by
        rify at past pos ⊢; linarith only [past,pos]
      exact (soon f early' (f.patch A.lo A.hi true) early' top row none).trans (small le_rfl)
    push Not at far
    refine far.le.trans ?_
    rify at past len half pos ⊢; linarith only [past,len,half,pos]
  have Mb : (M:Time) ≤ b := by rify at next bc pos ⊢; linarith only [next,bc,pos]
  have EM := soon f₀ early (f₀.patch A.lo A.hi true) early top row
    (fun c Mc cE => none c Mc (cE.trans_le (Eb.trans bw)))
  have bM : b ≤ (M:Time)+6*length j.s := by
    rify at EM bE len half pos ⊢; linarith only [EM,bE,len,half,pos]
  have cap : c+19*j.s.high+7*length j.s ≤ (M:Time)+14*length j.s := by
    rify at bM bc len half pos ⊢; linarith only [bM,bc,len,half,pos]
  refine (struck_soon init H hit before after bt tb warm₀ oa uw₀ strip early₆ Mb bM row (by omega)
    fun A' tA At Aw rowA hotA => ?_).trans cap
  exact far_of_rest ed early top on (Mb.trans (bt.trans tA)) Aw (At.trans cap) rowA hotA

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.column
