module

public import Cross22.Scout
public import Cross22.Geometry

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Cross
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
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Stage.Doom

open Spine Spine.Passage Spine.Passage.Chain

variable {E : Time} {D : Bool} {m : ℕ}


open Shoulder (Pick)
open Cradle.Glass.Reach (Before StockEnd)

/-- A local strip can span the strike when each of its physical
pitches is far enough from the strike column. -/
theorem observe (f : Before j e c X z x b E)
    (base : b ≤ u) (done : t ≤ e.v)
    (inside : k+m < j.s.Q) (far : ((m:ℤ)+30)*j.s.B ≤ |X-pitch j e.x k|)
    (y : ℤ) (line : ∃ h, y = pitch j e.x h)
    (close : |y-pitch j e.x k| ≤ (m:ℤ)*j.s.B) :
    Seventeen.Locus.Column j.A y u t ∧ ∀ s ∈ Set.Icc u t, viewed j.A y s := by
  obtain ⟨h,rfl⟩ := line
  have d := (pitchNear j e.x h k m).mp close
  have on : h < j.s.Q := d.1.trans_lt inside
  have dist : 30*(j.s.B:ℤ) ≤ |X-pitch j e.x h| := by
    have tri := abs_sub_le X (pitch j e.x h) (pitch j e.x k)
    rw [add_mul] at far
    omega
  have ca : c ≤ u+2*j.s.high := le_self_add.trans (f.base.trans (base.trans le_self_add))
  have floor : 2*j.s.high ≤ u :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans (f.floor.trans base)
  have quiet := (f.route.cluster.columns rfl ca h on dist).inside le_rfl done
  exact ⟨j.quiet_column quiet floor,fun _ range => j.quiet_see quiet floor range.1 range.2⟩

theorem wideObservation (f : Before j e c X z x b E)
    (base : b ≤ u) (done : t ≤ e.v) (order : u ≤ t)
    (span : t ≤ u+100000000000000*j.s.high)
    (hot : Onset.fullHeat j e.x t) (site : n < j.s.Q) :
    ∃ y, |y-pitch j e.x n| ≤ 12000000*(j.s.B:ℤ) ∧
      ∃ s ∈ Set.Icc u (u+4*j.s.high), belonging j.A e.x y s := by
  obtain ⟨k,bulk,on,far,kn,nk⟩ := broad j e.x X site
  have view := observe f base done (m:=1000000) (k:=k) (by omega) (by
    refine le_trans ?_ far
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have read : Debit.Wide.Slice j e.x (pitch j e.x k) u t :=
    ⟨f.route.init,span,fun y line lim => (view y line lim).2⟩
  obtain ⟨mem,heat⟩ := hot k bulk
  have width := Debit.broadWidth j
  obtain ⟨y,near,s,range,live,_⟩ := Debit.Wide.middle e k read (fun y d => (view y d.1 d.2).1)
    mem order (by omega)
  have pad := (pitchNear j e.x k n 10000000).mpr ⟨kn,nk⟩
  rw [Nat.cast_ofNat] at pad
  refine ⟨y,?_,s,range,live⟩
  have tri := abs_sub_le y (pitch j e.x k) (pitch j e.x n)
  omega

theorem nearObservation (f : Before j e c X z x b E)
    (base : b ≤ u) (done : t ≤ e.v) (order : u ≤ t)
    (span : t ≤ u+30000000000*j.s.high)
    (hot : Onset.fullHeat j e.x t) (side : sector j.s e.x (pitch j e.x i) D) :
    ∃ h, sector j.s e.x (pitch j e.x h) D ∧ h ≤ i+5200 ∧ i ≤ h+5200 ∧
      ∃ s ∈ Set.Icc u (u+4*j.s.high), belonging j.A e.x (pitch j e.x h) s := by
  obtain ⟨k,bulk,far,ki,ik,sectorAt⟩ := narrow j e.x X side
  have on : k+200 < j.s.Q := by unfold Dusk.Bulk at bulk;omega
  have view := observe f base done on (by
    refine le_trans ?_ far
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have read : Debit.Scout.Slice j e.x (pitch j e.x k) u t :=
    ⟨f.route.init,span.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _),
      fun y line lim => (view y line lim).2⟩
  obtain ⟨mem,heat⟩ := hot k bulk
  have width := Debit.broadWidth j
  obtain ⟨y,near,s,range,live,_⟩ := Debit.Scout.middle e k read (fun y d => (view y d.1 d.2).1)
    mem order span (by omega)
  obtain ⟨h,rfl⟩ := Debit.Wide.onLine live
  have d := (pitchNear j e.x h k 200).mp near
  exact ⟨h,sectorAt h d.1 d.2,by omega,by omega,s,range,live⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Cross
