module

public import Inlet23.Stock

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Inlet
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}

open Spine.Passage.Chain
variable {T : Time}

open Stage.Doom Spine Spine.Passage
variable {r : Soundings.Row j e}

/-- Full heat shortly after a genuine stock mark would put a member
within the forbidden neighborhood more than 540 million dwells earlier. -/
theorem coldStock (init : j.startBirth) (r : Soundings.Row j e)
    (ready : r.z+3000000000*j.s.high ≤ q) (site : n < j.s.Q)
    (base : Twelve.colony (pitch j r.o n) (atCell j.A ⟨pitch j r.o n,q⟩).toHead = r.o)
    (old : Mature (atCell j.A ⟨pitch j r.o n,q⟩) (15000000*j.s.Q))
    (start : q+1+20000000000*j.s.high ≤ v)
    (limit : v ≤ q+1+20000000000*j.s.high+1) (done : v ≤ r.T) :
    ¬Onset.fullHeat j r.o v := by
  intro full
  have pos := Damage.positive j.s
  have floor : 1000000002*j.s.high ≤ q :=
    (mul_le_mul_of_nonneg_right (by norm_num : (1000000002:Time) ≤ 3000000000)
      zero_le).trans (le_add_self.trans ready)
  obtain ⟨s,eq⟩ := exists_add_of_le floor
  rw [add_comm] at eq
  let w := s+2*j.s.high
  have sq : s ≤ q := le_self_add.trans eq.ge
  have wq : w ≤ q := by unfold w; rify at pos eq ⊢;linarith only [pos,eq]
  have qv : q ≤ v := le_self_add.trans (le_self_add.trans start)
  have past : r.z+18*j.s.high+10*j.s.high ≤ s := by
    rify at ready eq pos ⊢;linarith only [ready,eq,pos]
  have warm : 2*j.s.high ≤ s :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans (Span.floor past)
  have span : v ≤ s+100000000000000*j.s.high := by
    have high := Shoulder.unit j
    rify at high limit eq pos ⊢;linarith only [high,limit,eq,pos]
  have cover := (Damage.checked_from r.dry).paid past (qv.trans done) warm
    (qv.trans (span.trans (add_le_add_right (Debit.shortReach j) _)))
  obtain ⟨i,bul,lt,gt⟩ := Dusk.near j site
  have on : i < j.s.Q := by unfold Dusk.Bulk at bul;omega
  obtain ⟨mem,hi⟩ := full i bul
  have sw : s ≤ w := le_self_add
  obtain ⟨y,close,h,⟨lo,up⟩,live⟩ := Debit.Fjord.previous init r.dry (past.trans sw) done
    (wq.trans qv) (span.trans (add_le_add_left sw _)) mem (by omega) on
  refine Frost.excludesMore j cover base old ?_ live ?_ ?_
  · unfold w at lo
    rify at lo pos ⊢;linarith only [lo,pos]
  · unfold w at up
    rify at eq up pos ⊢;linarith only [eq,up,pos]
  have pad : |pitch j r.o i-pitch j r.o n| ≤ 2200*(j.s.B:ℤ) := by
    change |r.o+(i:ℤ)*j.s.B-(r.o+(n:ℤ)*j.s.B)| ≤ _
    rw [add_sub_add_left_eq_sub,←sub_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    exact mul_le_mul_of_nonneg_right (by rw [abs_le];omega) (by positivity)
  apply (abs_sub_le y (pitch j r.o i) (pitch j r.o n)).trans
  have : (0:ℤ) ≤ j.s.B := by positivity
  omega

def Post (r : Soundings.Row j e) (a : Time) :=
  ∃ p ∈ Set.Icc (r.z+3000000000*j.s.high) a, candidate j.r j.h r.o p ∧ patient j.r j.h r.o p

/-- The actual launch suffices for crossing, with no additional length.
Only a hot fallback can avoid the patient candidate. -/
theorem afterHit (init : j.startBirth) (r : Soundings.Row j e)
    (lo : r.z+10000000000000*halfRead j.s ≤ a) (before : a ≤ r.T)
    (entry : Thrust.launchRow j r.o a) (heat : Thrust.hot j r.o a) :
    Post r a ∨ ∃ v, r.z ≤ v ∧ v ≤ r.z+24000000000*j.s.high ∧ v ≤ r.T ∧
      Onset.fullHeat j r.o v := by
  have H := Span.wide j
  have pos := Damage.positive j.s
  have one := Shoulder.unit j
  obtain ⟨q,n,site,low,high,mark,spent⟩ := stockAfter r
    (by rify at lo H pos ⊢;linarith only [lo,H,pos]) before
  let p := q+1+20000000000*j.s.high
  have late : p+1 ≤ a := by
    unfold p;rify at high H lo one pos ⊢;linarith only [high,H,lo,one,pos]
  have qp : q ≤ p := le_self_add.trans le_self_add
  have v₀ := Nat.le_ceil p
  have v₁ := (Nat.ceil_lt_add_one (show 0 ≤ p from zero_le)).le
  by_cases full : Onset.fullHeat j r.o ⌈p⌉₊
  · have stop := v₁.trans (late.trans before)
    rcases mark with eq|⟨base,old⟩
    · refine .inr ⟨_,le_self_add.trans (low.trans (qp.trans v₀)),?_,stop,full⟩
      unfold p at v₁
      rify at eq v₁ pos one ⊢;linarith only [eq,v₁,pos,one]
    exact (coldStock init r low site base old v₀ v₁ stop full).elim
  have row := entry a ⟨le_rfl,le_self_add⟩
  have strip : Thrust.Strip j r.o (r.z+18*j.s.high) (q+1) a :=
    ⟨init,fun y near h left right => r.dry y near h left (right.trans (add_le_add_left before _)),
      by rify at pos low ⊢;linarith only [pos,low],spent,row⟩
  have peak : Onset.peak j r.o a := by
    intro i on
    have k : i < j.s.Q := by unfold Dusk.Bulk at on;omega
    exact ⟨Sprout.stamped row k,heat i k⟩
  obtain ⟨u,i,pu,ua,bul,small,warm⟩ := strip.cross le_rfl full late le_rfl peak
  have band : Thrust.Interval j r.o (r.z+18*j.s.high) (q+1) a u a i :=
    ⟨strip,pu,ua,bul,small,warm,le_rfl,peak⟩
  obtain ⟨h,uh,stop,good,patientAt⟩ := band.candidateAt
  exact .inl ⟨h,⟨low.trans (qp.trans (pu.trans uh)),stop.le.trans band.room⟩,good,patientAt⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Inlet
