module

public import Ports.Life
public import Wait.Held

/-! CLAUDE_1, 24 December 2026. §§17.5, 19.5, 20.2. **The ready-sample bound on a clean stretch.** Take three dates of a
neighbour, a stride apart, on a band without strikes. If it shows any word at all at the middle one, then all its cells
pass the age gate at the first or at the last. So a side loses at most two of the samples at which it shows a word. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon
open Stage Stage.Pending
open Damage
open Cradle.Glass.Onset (fullHeat bulk grid heated)
open WorkBand.Cycle WorkBand.Cycle.Shelter.Duet WorkBand.Cycle.Shelter.Duet.FirstInk
variable {g : Goal} {j : MachineStage g} {o x : ℤ} {a b c d h s t u v w A E T : Time} {i k M : ℕ}

/-- A row which stays whole for a while still is ready now. -/
theorem ready_before (body : j.BodyStrip o s E (j.s.Q/2)) (lead : s+150*arc j.s ≤ t) (rest : t+600*arc j.s ≤ E) :
    Ready j o t := by
  obtain ⟨one,half,big,_⟩ := arc_sizes j
  have wide := Debit.broadWidth j
  have L := large j
  obtain ⟨s1,s2,s3,s4⟩ := shares j
  have H : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have mb : Uniform.Live.margin j.s+j.s.plan.R*j.s.next.P*j.s.Q = blindAges j.s := by unfold blindAges; omega
  have on : j.s.Q/2 < j.s.Q := by omega
  let w := EarlyStrip.margin j s
  have wt : w+2000*(j.s.Q:Time)*j.s.high ≤ t := by
    unfold w EarlyStrip.margin
    unfold halfRead at big half
    rify at lead big half ⊢
    have := NNReal.coe_nonneg j.s.high
    nlinarith only [lead,big,half,this,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j.s.Q) this]
  have wt' : w ≤ t := le_self_add.trans wt
  have tE : t ≤ E := le_self_add.trans rest
  have up := body.monotone on (le_refl w) wt' tE
  have stop : stopAt j.s+shrinkAges*j.s.Q = j.s.U := by have := body.fund.fit; omega
  rw [show shrinkAges = 10200000000 from rfl] at stop
  have low : Uniform.Live.margin j.s+j.s.Q < (stateRow j.r j.h o t (j.s.Q/2)).age.val := by
    by_contra! small
    have price := body.risen on (le_refl w) (by omega) wt tE
    have nat : 149*blindAges j.s+132*(j.s.U-(stateRow j.r j.h o t (j.s.Q/2)).age.val) ≤
        1900*j.s.Q+132*(j.s.U-(stateRow j.r j.h o w (j.s.Q/2)).age.val) := by
      have : ((149*blindAges j.s+132*(j.s.U-(stateRow j.r j.h o t (j.s.Q/2)).age.val):ℕ):Time)*j.s.high ≤
          ((1900*j.s.Q+132*(j.s.U-(stateRow j.r j.h o w (j.s.Q/2)).age.val):ℕ):Time)*j.s.high := by
        have lead' : w+149*arc j.s ≤ t := by
          unfold w EarlyStrip.margin
          rify at lead big half ⊢
          linarith only [lead,big,half,NNReal.coe_nonneg j.s.high]
        unfold arc at lead'
        push_cast at price ⊢
        rify at lead' price ⊢
        nlinarith only [lead',price]
      exact_mod_cast le_of_mul_le_mul_right this H
    omega
  refine ready_of (body.rows t ⟨le_self_add.trans wt',tE⟩) low ?_
  by_contra! high
  have fin := body.ends on wt' (by omega)
  have nat : 600*blindAges j.s ≤ 20000*j.s.Q+4*(132*(j.s.U-(stateRow j.r j.h o t (j.s.Q/2)).age.val)) := by
    have : ((600*blindAges j.s:ℕ):Time)*j.s.high ≤
        ((20000*j.s.Q+4*(132*(j.s.U-(stateRow j.r j.h o t (j.s.Q/2)).age.val)):ℕ):Time)*j.s.high := by
      have two := rest.trans fin
      unfold arc at two
      push_cast at two ⊢
      rify at two ⊢
      nlinarith only [two]
    exact_mod_cast le_of_mul_le_mul_right this H
  omega

/-- A hot launch row is whole for two dwells. -/
theorem launched (f : Strip j o d w E) (early : w+20000000000*j.s.high ≤ s) (row : launchRow j o s) (heat : hot j o s)
    (room : s+2*j.s.high ≤ E) : (∀ v ∈ Set.Icc s (s+2*j.s.high), members j.r j.h o v) ∧ j.openAge o (j.s.Q/2) s ∧
      ∀ v, s ≤ v → v ≤ s+Pace.block j → v ≤ E → members j.r j.h o v → j.belowAt o (j.s.Q/2) v := by
  have wide := Debit.broadWidth j
  have big := large j
  have warm (i : ℕ) (ink : Dusk.Bulk j.s i) : heated j o s i :=
    ⟨row_mem (row s ⟨le_rfl,le_self_add⟩) (bulk ink).site,by have := heat i (bulk ink).site; omega⟩
  have mid := heat (j.s.Q/2) (by omega)
  change _ ≤ min (stateRow j.r j.h o s (j.s.Q/2)).age.val (j.s.U-(stateRow j.r j.h o s (j.s.Q/2)).age.val) at mid
  have opened : j.openAge o (j.s.Q/2) s := by
    change (stateRow j.r j.h o s (j.s.Q/2)).age.val+4000*j.s.Q < j.s.U
    omega
  refine ⟨fun v dv => ?_,opened,fun v sv near done full => ?_⟩
  · have full := row v ⟨dv.1,dv.2.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)⟩
    refine one_period full fun i ink => ⟨row_mem full (bulk ink).site,?_⟩
    obtain ⟨_,lo,hi⟩ := f.rise early ink (warm i ink) dv.1 (dv.2.trans (add_le_add_right (by
      unfold Pace.block; exact mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)) (dv.2.trans room)
    have now := heat i (bulk ink).site
    change _ ≤ min (posAge j (pitch j o i) s) (j.s.U-posAge j (pitch j o i) s) at now
    change _ ≤ 8*min (posAge j (pitch j o i) v) (j.s.U-posAge j (pitch j o i) v)
    omega
  have ink : Dusk.Bulk j.s 1000 := by unfold Dusk.Bulk; omega
  obtain ⟨_,_,hi⟩ := f.rise early ink (warm _ ink) sv near done
  have now := heat 1000 (bulk ink).site
  change _ ≤ min (posAge j (pitch j o 1000) s) (j.s.U-posAge j (pitch j o 1000) s) at now
  have dist := pitch_distance (n:=j.s.Q) full.2.1 (by omega : 1000 < j.s.Q) _ (by omega : j.s.Q/2 < j.s.Q) (by omega) (by omega)
  change (stateRow j.r j.h o v (j.s.Q/2)).age.val ≤ posAge j (pitch j o 1000) v+_ at dist
  change (stateRow j.r j.h o v (j.s.Q/2)).age.val+j.s.Q < j.s.U
  omega

/-- **The first or the last of three dates is ready**, if any word is shown at the middle one. -/
theorem first_or_last (init : j.startBirth) (dry : j.clearBand o d T) (start : d+1000*arc j.s ≤ t)
    (tu : t+1000*arc j.s ≤ u) (uv : u+1000*arc j.s ≤ v) (vT : v ≤ T) (soon₀ : 4*v ≤ 4*t+j.s.next.low)
    (shown : Nineteen.supported j.r j.h o c u) : Ready j o t ∨ Ready j o v := by
  obtain ⟨one,half,big,nl⟩ := arc_sizes j
  have wide := Debit.broadWidth j
  have L := large j
  have pos : 0 < halfRead j.s := by
    rify at one half ⊢; linarith only [one,half]
  have ap : 0 < arc j.s := by
    rify at pos big ⊢; linarith only [pos,big]
  have uT : u ≤ T := (le_self_add.trans uv).trans vT
  let a := t-500*arc j.s
  have at' : a+500*arc j.s = t := tsub_add_cancel_of_le (by
    refine le_trans ?_ start
    exact (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_add_self)
  by_cases cap : ∃ f, a ≤ f ∧ f ≤ u ∧ captures j.r j.h o f
  · obtain ⟨f,af,fu,cap⟩ := cap
    refine .inr (ready_after cap (dry_to dry vT) ?_ ?_ ?_)
    · rify at start at' af big half one pos ⊢; linarith only [start,at',af,big,half,one,pos]
    · rify at uv fu ap ⊢; linarith only [uv,fu,ap]
    rify at soon₀ at' af nl ap ⊢; linarith only [soon₀,at',af,nl,ap]
  left
  push Not at cap
  obtain ⟨got,cu,_,link⟩ := shown
  have ca : c < a := by by_contra! le; exact cap c le cu got
  obtain ⟨z,cz,zu,uz,entry⟩ := link u ⟨cu,le_rfl⟩
  rw [two_halves] at uz
  have row : cohort j.r j.h o z := entry.2.2
  obtain ⟨X,b,owner⟩ := WorkBand.Cycle.Shelter.Duet.FirstInk.latest (g:=g) (j:=j) (row_mem row (by omega : 0 < j.s.Q))
  have bz := owner.2.1
  have ba : b ≤ a+halfRead j.s := by
    by_contra! late
    let q := b-halfRead j.s
    have qb : q+halfRead j.s = b := tsub_add_cancel_of_le (le_add_self.trans late.le)
    have aq : a < q := lt_of_add_lt_add_right (late.trans_eq qb.symm)
    obtain ⟨y,_,yq,qy,old⟩ := link q ⟨(ca.trans aq).le,(le_self_add.trans qb.le).trans (bz.trans zu)⟩
    rw [two_halves] at qy
    refine owner.1.2 _ y ?_ ?_ (row_mem old.2.2 (by omega : 0 < j.s.Q))
    · refine yq.trans_lt ?_
      rw [←qb]; exact lt_add_of_pos_right _ pos
    rw [mul_assoc]
    change b ≤ y+600*halfRead j.s
    rify at qb qy pos ⊢; linarith only [qb,qy,pos]
  have f := owned init (dry_to dry (zu.trans uT)) owner le_rfl row row
  let w := max b (d+10*j.s.high)+1202*halfRead j.s
  change Strip j o d w z at f
  have wa : w ≤ a+1300*halfRead j.s := by
    unfold w
    rcases le_total b (d+10*j.s.high) with h|h
    · rw [max_eq_right h]; rify at start at' big half pos ⊢; linarith only [start,at',big,half,pos]
    rw [max_eq_left h]; rify at ba pos ⊢; linarith only [ba,pos]
  have zlo : t+999*arc j.s ≤ z := by rify at tu uz big pos ⊢; linarith only [tu,uz,big,pos]
  have len : length j.s = 10000000000000000000*halfRead j.s := rfl
  obtain ⟨s,lo,hi,launch,heat⟩ := f.peak wa (by
    rw [len]; rify at zlo at' big pos ⊢; linarith only [zlo,at',big,pos])
  rw [len] at hi
  have early : w+20000000000*j.s.high ≤ s := by
    rify at wa lo half pos ⊢; linarith only [wa,lo,half,pos]
  have st : s+400*arc j.s ≤ t := by rify at hi at' big pos ⊢; linarith only [hi,at',big,pos]
  have room : s+2*j.s.high ≤ z := by
    rify at st zlo big half pos ⊢; linarith only [st,zlo,big,half,pos]
  obtain ⟨rows,young,calm⟩ := launched f early launch heat room
  have ds : d+j.s.high ≤ s := by
    have dw : d+10*j.s.high ≤ w := f.warm
    rify at dw early ⊢; linarith only [dw,early,NNReal.coe_nonneg j.s.high]
  rcases body_from f.dry ds room rows young with body|⟨h,sh,hz,body,high⟩
  · refine ready_before body ?_ ?_
    · rify at st big pos ⊢; linarith only [st,big,pos]
    rify at zlo big pos ⊢; linarith only [zlo,big,pos]
  rcases le_total (t+600*arc j.s) h with long|short
  · refine ready_before body ?_ long
    rify at st big pos ⊢; linarith only [st,big,pos]
  exfalso
  have far : s+Pace.block j < h := by
    by_contra! le
    exact high (calm h sh.le le hz (body.rows h ⟨sh.le,le_rfl⟩))
  unfold Pace.block at far
  have Mh : (⌊h⌋₊:Time) ≤ h := Nat.floor_le zero_le
  have hM := (Nat.lt_floor_add_one h).le
  have sM : s+130000000*j.s.high ≤ (⌊h⌋₊:Time) := by
    rify at far hM one ⊢; linarith only [far,hM,one]
  have late : EarlyStrip.margin j s ≤ (⌊h⌋₊:Time) :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans sM
  have on : j.s.Q/2 < j.s.Q := by omega
  obtain ⟨K,rise,time⟩ := body.climbs on late Mh le_rfl
  have K2 : K ≤ 1 := by
    have ratio : 2*j.s.high ≤ 3*j.s.low := (limits j.s).2.2.2.2
    by_contra! k
    have k2 : (2:Time) ≤ K := by exact_mod_cast k
    have := mul_le_mul_of_nonneg_right k2 (zero_le (a:=j.s.low))
    rify at this time hM ratio one
    linarith only [this,time,hM,ratio,one]
  have mem := body.rows (⌊h⌋₊:Time) ⟨le_self_add.trans late,Mh⟩
  change ¬(stateRow j.r j.h o h (j.s.Q/2)).age.val+j.s.Q < j.s.U at high
  have dist := pitch_distance (n:=j.s.Q) mem.2.1 (by omega : 1000 < j.s.Q) _ on (by omega) (by omega)
  change (stateRow j.r j.h o ⌊h⌋₊ (j.s.Q/2)).age.val ≤ posAge j (pitch j o 1000) ⌊h⌋₊+_ at dist
  have grow : j.s.growing+13*j.s.Q = j.s.U := by unfold Level.U Level.stop; omega
  have ed := f.patch (i:=1000) (by omega) (by omega) true
  have wM : w+20000000000*j.s.high ≤ (⌊h⌋₊:Time) := early.trans (le_self_add.trans sM)
  have fin := soon f wM ed wM (by
    change j.s.growing ≤ posAge j (pitch j o 1000) ⌊h⌋₊
    omega) mem (fun e Me ez got => cap e (by
      rify at Me sM lo pos ⊢; linarith only [Me,sM,lo,pos,NNReal.coe_nonneg j.s.high]) (ez.le.trans zu) got)
  rw [len] at fin
  rify at fin Mh short zlo big pos
  linarith only [fin,Mh,short,zlo,big,pos]

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.first_or_last
