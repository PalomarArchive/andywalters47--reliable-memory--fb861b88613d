module

public import Wait.Past

/-! CLAUDE_1, 22 December 2026. §17.5. A warm row after the strike has a low site, because the
last full row before the strike is seen through it. -/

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
open Cradle.Glass.Onset (bulk)
variable {oY : ℤ} {oA oV : Time}
variable {g : Goal} {j : MachineStage g} {o x y X : ℤ} {a b c t u v w w₀ d d₀ l s z E E₀ T A o' p q r : Time}
    {i k n m N M K : ℕ}

/-- Enough blocks for one lookback, at a sixty-fifth of a width. -/
private theorem blocks (Q : ℕ) (big : 100000000000000000000000000000000 ≤ Q) :
    ∃ n : ℕ, 2*Q+30000000100 ≤ n*131000000 ∧ 65*(n*1000000) ≤ Q+19500000000 := by
  have h := Nat.div_add_mod Q 65000000
  have m := Nat.mod_lt Q (show 0 < 65000000 by decide)
  obtain ⟨q,hq⟩ : ∃ q, q = Q/65000000 := ⟨_,rfl⟩
  rw [←hq] at h
  obtain ⟨c,hc⟩ : ∃ c : ℕ, c = 300 := ⟨_,rfl⟩
  refine ⟨q+c,?_,?_⟩
  · rw [Nat.add_mul]; omega
  rw [Nat.add_mul]; omega

/-- **Through the strike.** A site away from the strike that is warm at N was a warm member at the
last full row E₀ before the strike, and hardly younger. -/
theorem through (band : j.protectedBand oY oA o' oV)
    (hit : j.strike oY o' oV X c) (oa : o'+5*j.s.high ≤ a)
    (before : Spent (g:=g) j oY a E₀) (row : cohort j.r j.h oY E₀)
    (aE : a+20000000000*j.s.high ≤ E₀)
    (f : Strip j oY u (u+200000*j.s.high) E) (Ev : E ≤ oV)
    (Eu : E₀ ≤ u) (uE : u ≤ E₀+3*halfRead j.s) (uN : u ≤ (N:Time)) (NE : (N:Time) ≤ E)
    (near : (N:Time) ≤ E₀+2*halfRead j.s+30000000100*j.s.high)
    (inside : Dusk.Bulk j.s i) (far : 460*(j.s.B:ℤ) ≤ |X-pitch j oY i|)
    (warm : heated j oY N i) (up : j.s.Q < 7*posAge j (pitch j oY i) N) :
    belonging j.A oY (pitch j oY i) E₀ ∧
      posAge j (pitch j oY i) E₀ ≤ posAge j (pitch j oY i) N ∧
      65*posAge j (pitch j oY i) N ≤ 65*posAge j (pitch j oY i) E₀+j.s.Q+19500000000 := by
  have wide := Debit.broadWidth j
  have pos := Damage.positive j.s
  have half := Span.wide j
  obtain ⟨m,lo,hi,dir,rfl⟩ := (bulk inside).position
  have aE' : a ≤ E₀ := le_self_add.trans aE
  have ed : Phase.Flank.Side j oY dir m a E := by
    refine side_of_hit band hit oa Ev lo hi far f.row ?_
    intro k on off z date home old
    rcases le_total z E₀ with h|h
    · exact before z ⟨date.1,h⟩ _ home old
    rcases le_total (u+200000*j.s.high) z with h'|h'
    · exact f.spent z ⟨h',date.2⟩ _ home old
    obtain ⟨l,ll⟩ := exists_add_of_le (show 2*j.s.high ≤ E₀ by
      rify at aE pos ⊢; linarith only [aE,pos,NNReal.coe_nonneg a])
    rw [add_comm] at ll
    have base : o'+2*j.s.high ≤ l := by
      rify at oa aE ll pos ⊢; linarith only [oa,aE,ll,pos]
    have floor : 2*j.s.high ≤ l := le_add_self.trans base
    have quiet := hit_columns band hit base (date.2.trans Ev) k on off
    have col := j.quiet_column quiet floor
    have past : l+j.s.high < E₀ := by
      rify at ll pos ⊢; linarith only [ll,pos]
    have seen := j.quiet_see quiet floor (le_self_add.trans past.le) h
    have span : z ≤ l+reachSpan j.s := by
      unfold reachSpan
      rw [mul_assoc]
      change _ ≤ l+10000000*halfRead j.s
      rify at h' uE ll half pos ⊢; linarith only [h',uE,ll,half,pos]
    have was := col.old_role (j.table (funds j)) j.orders span old (by
      change 15000000*j.s.Q ≤ 6*attribUnits*j.s.Q+3*delta+3
      rw [show attribUnits = 846302829 by decide]
      omega) past h seen
    exact was.2 (row.2 k on).2
  obtain ⟨n,pay,cheap⟩ := blocks j.s.Q wide
  have hot := warm.2
  change _ ≤ 8*min (posAge j (Phase.Flank.P j oY dir m) N)
    (j.s.U-posAge j (Phase.Flank.P j oY dir m) N) at hot
  change j.s.Q < 7*posAge j (Phase.Flank.P j oY dir m) N at up
  have pay' : (2*j.s.Q+30000000100:Time)*j.s.high ≤ ((n:Time)*131000000)*j.s.high :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast pay) zero_le
  have got := side_back ed n aE (Eu.trans uN) NE (by
    unfold Pace.block
    unfold halfRead at near
    rify at near pay' ⊢; linarith only [near,pay']) warm.1 (by omega) (by omega)
  exact ⟨got.1,got.2.1,by
    have := got.2.2
    change posAge j (pitch j oY (Spine.edge j.s dir m)) N ≤
      posAge j (pitch j oY (Spine.edge j.s dir m)) E₀+n*1000000 at this
    omega⟩

/-- The whole last row before the strike was warm, if the row at N is warm, past low, and not
beside its cut. -/
theorem warm_before (row : cohort j.r j.h o E₀)
    (back : ∀ k, Dusk.Bulk j.s k → 460*(j.s.B:ℤ) ≤ |X-pitch j o k| →
      posAge j (pitch j o k) E₀ ≤ posAge j (pitch j o k) N ∧
      65*posAge j (pitch j o k) N ≤ 65*posAge j (pitch j o k) E₀+j.s.Q+19500000000)
    (up : ∀ k, Dusk.Bulk j.s k → j.s.Q < 7*posAge j (pitch j o k) N)
    (down : ∀ k, Dusk.Bulk j.s k → posAge j (pitch j o k) N+j.s.Q ≤ j.s.U) :
    fullHeat j o E₀ := by
  have wide := Debit.broadWidth j
  intro i inside
  have site := (bulk inside).site
  obtain ⟨k,ink,left,right,off⟩ := away inside o X
  obtain ⟨le,ge⟩ := back k ink off
  have one := up k ink
  have two := down k ink
  have near := cohort_near row site (bulk ink).site left right
  refine ⟨Sprout.stamped row site,?_⟩
  change min (posAge j (pitch j o k) E₀) (j.s.U-posAge j (pitch j o k) E₀) ≤ _ at near
  omega

/-- **The row at N has a low site.** Otherwise the last full row before the strike was already warm,
and it had either not turned yet or settled before. -/
theorem low_after_turn (band : j.protectedBand oY oA o' oV)
    (hit : j.strike oY o' oV X c)
    (f₀ : Strip j oY d₀ a E₀) (oa : o'+5*j.s.high ≤ a) (aE : a+20000000000*j.s.high ≤ E₀)
    (f : Strip j oY u (u+200000*j.s.high) E) (Ev : E ≤ oV)
    (Eu : E₀ ≤ u) (uE : u ≤ E₀+3*halfRead j.s) (uN : u+200000*j.s.high+20000000000*j.s.high ≤ (N:Time))
    (near : (N:Time) ≤ E₀+2*halfRead j.s+30000000100*j.s.high)
    (NA : (N:Time) ≤ A) (done : A ≤ E) (heat : hot j oY A)
    (all : ∀ t ∈ Set.Icc (N:Time) A, fullHeat j oY t)
    (turn : (∃ p : ℕ, a+20000000000*j.s.high ≤ (p:Time) ∧ (p:Time) ≤ E₀ ∧ ¬fullHeat j oY p ∧
        ∀ v, (p:Time) ≤ v → v ≤ E₀ → candidate j.r j.h oY v → ¬patient j.r j.h oY v) ∨
      (members j.r j.h oY E₀ ∧ j.s.U ≤ (stateRow j.r j.h oY E₀ (j.s.Q/2)).age.val+2*j.s.Q)) :
    ∃ i, Dusk.Bulk j.s i ∧ 7*posAge j (pitch j oY i) N ≤ j.s.Q := by
  by_contra! up
  have wide := Debit.broadWidth j
  have big := large j
  have NE := NA.trans done
  have uN' : u ≤ (N:Time) := (le_self_add.trans le_self_add).trans uN
  have down (k) (ink : Dusk.Bulk j.s k) :
      posAge j (pitch j oY k) N+10000000000*j.s.Q ≤ j.s.U := by
    have rise := f.rises uN NA done all ink
    have top := heat k (bulk ink).site
    change _ ≤ min (posAge j (pitch j oY k) A) (j.s.U-posAge j (pitch j oY k) A) at top
    omega
  have back (k) (ink : Dusk.Bulk j.s k) (off : 460*(j.s.B:ℤ) ≤ |X-pitch j oY k|) :=
    (through band hit oa f₀.spent f₀.row aE f Ev Eu uE uN' NE near ink off
      (all N ⟨le_rfl,NA⟩ k ink) (up k ink)).2
  have warm : fullHeat j oY E₀ := warm_before f₀.row back up (fun k ink => by
    have := down k ink; omega)
  have mem := one_period f₀.row warm
  rcases turn with ⟨p,ap,pE,cold,none⟩|⟨_,old⟩
  · have late : (p:Time)+1 ≤ E₀ := by
      have le := Nat.le_floor pE
      have ne : p ≠ ⌊E₀⌋₊ := fun eq => cold (by rw [eq]; exact (grid j oY E₀).mp warm)
      have := (Nat.cast_le (α:=Time)).mpr (show p+1 ≤ ⌊E₀⌋₊ from lt_of_le_of_ne le ne)
      rw [Nat.cast_succ] at this
      exact this.trans (Nat.floor_le zero_le)
    rcases f₀.fresh ap (by rwa [Nat.ceil_natCast]) late le_rfl warm with ⟨v,pv,vE,cand,full⟩|⟨i,ink,low⟩
    · exact none v pv vE cand full
    obtain ⟨k,ink',left,right,off⟩ := away ink oY X
    have level := pitch_distance (n:=3000) mem.2.1 (bulk ink).site _ (bulk ink').site left right
    have one := back k ink' off
    have two := up k ink'
    change posAge j (pitch j oY k) E₀ ≤ posAge j (pitch j oY i) E₀+3000 at level
    omega
  have ink : Dusk.Bulk j.s 4000 := by unfold Dusk.Bulk; omega
  obtain ⟨k,ink',left,right,off⟩ := away ink oY X
  have mid : j.s.Q/2 < j.s.Q := by omega
  have site := (bulk ink').site
  have level := pitch_distance (n:=j.s.Q) mem.2.1 site _ mid (by omega) (by omega)
  change (stateRow j.r j.h oY E₀ (j.s.Q/2)).age.val ≤ posAge j (pitch j oY k) E₀+_ at level
  have one := back k ink' off
  have two := down k ink'
  omega

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust

#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.through
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.low_after_turn
