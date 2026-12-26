module

public import Reach22.Anchor

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Spine

variable {y : ℤ}

namespace Passage
open Seventeen.Locus

namespace Chain

structure SightBand (j : MachineStage g) (o : ℤ) (a t : Time) : Prop where
  dry : Coverage (g:=g) j o a t
  seen : Sightings j o (a+3014000000000*j.s.high) t
  floor : 4*j.s.high ≤ a
  spent : Spent (g:=g) j o a t
  room : a+3014000000000*j.s.high ≤ t
  paid : ∀ v ∈ Set.Icc a (a+3014000000000*j.s.high),
    ∀ x, belonging j.A o x v → j.PaidExit x v

namespace SightBand
variable (W : SightBand (g:=g) j o a t)
include W

theorem roll (au : a ≤ u) (cap : u ≤ a+3000000000000*j.s.high) :
    SightWindow (g:=g) j o u t := by
  have end' : u+14000000000*j.s.high ≤ a+3014000000000*j.s.high := by
    refine (add_le_add_left cap _).trans ?_
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have seen : Sightings j o (u+14000000000*j.s.high) t := by
    intro k site D side
    obtain ⟨s,date,mem⟩ := W.seen k site D side
    exact ⟨s,⟨end'.trans date.1,date.2⟩,mem⟩
  exact ⟨W.dry.later au,seen,W.floor.trans au,
    fun _ h => W.spent _ ⟨au.trans h.1,h.2⟩,end'.trans W.room,
    fun _ h => W.paid _ ⟨au.trans h.1,h.2.trans end'⟩⟩

theorem horizon : a+3000000000000*j.s.high ≤ t :=
  (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans W.room

theorem side (date : v ∈ Set.Icc (a+6600000000*j.s.high) (a+3000000000000*j.s.high))
    (way : aimed j.s o x D 64) :
    belonging j.A o x v ∧ joining (g:=g) j o x D v := by
  obtain ⟨d,eq⟩ := exists_add_of_le date.1
  rw [add_right_comm] at eq
  have earlier : a+d ≤ a+3000000000000*j.s.high :=
    le_self_add.trans (eq.ge.trans date.2)
  refine sightSixtyFour (W.roll le_self_add earlier) eq.ge ?_ way
  rw [eq,add_assoc,←add_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

theorem throughout (on : i < j.s.Q)
    (au : a ≤ u) (uv : u ≤ v) (stop : v ≤ a+3014000000000*j.s.high) :
    Lane (g:=g) j o (pitch j o i) u v := by
  have roof := stop.trans W.room
  have start : 2*j.s.high ≤ u :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans
      (W.floor.trans au)
  have span : v ≤ u+reachSpan j.s := by
    refine stop.trans (add_le_add au ?_)
    unfold reachSpan
    apply mul_le_mul_of_nonneg_right _ zero_le
    exact_mod_cast (by have := stockWidth j;omega : 3014000000000 ≤ 10000000*j.s.Q)
  have area := (W.dry.paid au roof start span).check i on (pitch j o i) (by simp)
  refine ⟨(W.roll le_rfl le_self_add).tested au uv roof _ on,area.1,area.2,?_,?_,span⟩
  · exact fun z h => W.spent z ⟨au.trans h.1,h.2.trans roof⟩ _
  exact fun z h => W.paid z ⟨au.trans h.1,h.2.trans stop⟩ _

theorem panel : Panel (g:=g) j o a (a+3000000000000*j.s.high) := by
  refine ⟨fun i h => W.throughout (slotIn _ h) le_rfl le_self_add
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _),?_⟩
  intro v date i boundary
  have := reach_modulus j.s
  rcases boundary with rfl|rfl
  · apply (W.side date (aimPitch (D:=true) (i:=slot j.s 0) (slotIn _ (by omega)) ?_)).1
    simp only [slot,Twelve.center,↓reduceIte];omega
  apply (W.side date (aimPitch (D:=false) (i:=slot j.s 128) (slotIn _ le_rfl) ?_)).1
  simp only [slot,Twelve.center,Bool.false_eq_true,↓reduceIte];omega

end SightBand

namespace SightBand
variable (W : SightBand (g:=g) j o a t)
include W

/-- The two outside bands point inward. A solid panel joins
these inward observations on every consecutive pair. -/
theorem tile (date : v ∈ Set.Icc (a+6600000000*j.s.high) (a+3000000000000*j.s.high))
    (core : solid (g:=g) j o a v) (on : i+1 < j.s.Q) :
    belonging j.A o (pitch j o i) v ∧ belonging j.A o (pitch j o (i+1)) v ∧
      j.contact (pitch j o i) true v := by
  have east' : near j.A (pitch j o i) true = pitch j o (i+1) := forward_site _ _ _
  have west' : near j.A (pitch j o (i+1)) false = pitch j o i := by
    rw [←east'];exact opposite_pitch j _ true
  by_cases left : (i:ℤ)+64 ≤ Twelve.center j.s
  · obtain ⟨m,p,h⟩ := W.side date (aimPitch (D:=true) (o:=o) (i:=i) (by omega) left)
    rw [east'] at p
    exact ⟨m,p,h⟩
  by_cases right : Twelve.center j.s+64 ≤ (i:ℤ)+1
  · obtain ⟨m,p,h⟩ := W.side date (aimPitch (D:=false) (o:=o) on (by simpa using right))
    rw [west'] at p
    refine ⟨p,m,opposite_contact.mp ?_⟩
    rw [east']
    exact h
  have := reach_modulus j.s
  let m := i-((Twelve.center j.s).toNat-64)
  have ok : m < 128 := by unfold m;unfold Twelve.center at *;omega
  have eq : slot j.s m = i := by unfold slot m;unfold Twelve.center at *;omega
  have succ : slot j.s (m+1) = i+1 := by unfold slot at eq ⊢;omega
  have bond := core m ok
  have sides := pair bond
  have meet := firm.contact bond (W.panel.lane m ok.le) (by rw [east];exact W.panel.lane _ ok) date.2
  unfold onRow siteAt at sides
  unfold siteAt at meet
  rw [eq,succ] at sides
  rw [eq] at meet
  exact ⟨sides.1,sides.2,meet⟩

theorem whole (date : v ∈ Set.Icc (a+6600000000*j.s.high) (a+3000000000000*j.s.high))
    (core : solid (g:=g) j o a v) : addressed j.A o v := by
  have placed k (on : k < j.s.Q) :
      (Seventeen.row j.A o v k).kind = .member ∧ (Seventeen.row j.A o v k).addr.val = (k:ℤ) := by
    have m : belonging j.A o (pitch j o k) v := by
      cases k with
      | zero => exact (W.tile date core (i:=0) (by have := reach_modulus j.s;omega)).1
      | succ k => exact (W.tile date core on).2.1
    have here : pitch j o k = o+(k:ℤ)*j.s.B := rfl
    refine ⟨m.2,?_⟩
    change (atCell j.A ⟨pitch j o k,v⟩).addr.val = _
    simpa using matchPitch (c:=atCell j.A ⟨pitch j o k,v⟩) here m.1 0 (by simp)
  refine ⟨⟨⟨?_,?_⟩,?_⟩,placed⟩
  · intro k on
    simp [(placed _ on).1,Kind.live]
  · intro k on
    have held := (W.tile date core on).2.2
    change j.contact (Seventeen.baseAt j.A o k) true v at held
    unfold Stage.contact at held
    rw [forward_site] at held
    exact held
  intro k on
  rw [Twelve.index,(placed k on).2,Int.emod_eq_of_lt (by omega) (by omega)]

end SightBand



theorem SightBand.cohort {g : Goal} {j : MachineStage g} {o : ℤ} {a t : Time}
    (W : SightBand (g:=g) j o a t) :
    ∃ v, a+6600000000*j.s.high ≤ v ∧ v+3*j.s.high ≤ a+3000000000000*j.s.high ∧
      ∀ z ∈ Set.Icc v (v+3*j.s.high), Nineteen.cohort j.r j.h o z := by
  obtain ⟨v,start,stop,run⟩ := closedBand W.panel le_rfl
  refine ⟨v,start,stop,?_⟩
  intro z range
  have band := W.whole ⟨start.trans range.1,range.2.trans stop⟩ (run z range)
  exact cohort_of_addressed (M:=j.M) (c:=j.c) rfl rfl j.ground band

theorem SightBand.patientCohort {g : Goal} {j : MachineStage g} {o : ℤ} {a t : Time}
    (W : SightBand (g:=g) j o a t) :
    ∃ v, a+6600000000*j.s.high ≤ v ∧ v+900000000001*j.s.high ≤ a+3000000000000*j.s.high ∧
      ∀ z ∈ Set.Icc v (v+900000000001*j.s.high), Nineteen.cohort j.r j.h o z := by
  obtain ⟨v,start,stop,run⟩ := longBand W.panel le_rfl
  refine ⟨v,start,stop,?_⟩
  intro z range
  have band := W.whole ⟨start.trans range.1,range.2.trans stop⟩ (run z range)
  exact cohort_of_addressed (M:=j.M) (c:=j.c) rfl rfl j.ground band

end Chain
end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

