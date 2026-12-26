module

public import Reach22.Wings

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

def SightAnchorStep : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o x : ℤ} {a t b : Time} {n : ℕ} {D : Bool},
    SightWindow (g:=g) j o a t → b ≤ a+11000000000*j.s.high →
    aimed j.s o x D (n+21) →
    belonging j.A o (near j.A x D) b →
    Gap15.loadAt j.fields ⟨near j.A x D,b⟩ ≤ n →
    stands (g:=g) j o x D (earned j.s a (n+1)) b

/-- The old sector argument need not reach the middle. Already
from radius 64 there is never a gap, on both sides simultaneously. -/
def SightSixtyFour : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o x : ℤ} {a t v : Time} {D : Bool},
    SightWindow (g:=g) j o a t → a+6600000000*j.s.high ≤ v →
    v+500000000*j.s.high ≤ a+9500000000*j.s.high →
    aimed j.s o x D 64 → belonging j.A o x v ∧ joining (g:=g) j o x D v

theorem sightAnchor : SightAnchorStep := by
  intro g j o x a t b k D W stop aim active load
  induction k using Nat.strong_induction_on generalizing b x with
  | ind k ih =>
    intro v time here
    have space : earned j.s a k+3200500*j.s.high ≤ v := time.1
    have warm := earnedFloor j.s a k
    have early := warm.trans (le_self_add.trans space)
    have au : a ≤ earned j.s a k := le_self_add.trans warm
    have ab := au.trans ((le_self_add.trans space).trans time.2)
    have end' : b ≤ a+14000000000*j.s.high :=
      stop.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
    have L := aim.sightLane W le_rfl ab end'
    have inner : aimed j.s o (near j.A x D) D (k+20) := aim.next
    have R := inner.sightLane W le_rfl ab end'
    refine heldBy L R warm space time.2 aim (by omega) ?_ here
    rcases R.story (early.trans time.2) le_rfl active with old|⟨u,z,dir,gift⟩
    · intro c paid _ _
      exact R.run (au.trans paid.1) paid.2 time.2 (fun _ e =>
        (old _ ⟨warm.trans (paid.1.trans e.1),e.2.trans time.2⟩).2)
    have price := gift.price (R.scan le_rfl) (j.protocol (Sprout.funds j)) j.clearClock
    have before : a < z := le_self_add.trans_lt (gift.first.trans gift.prior)
    have debit := price.resolve_right (stop.trans_lt
      (add_lt_add before (beforeRelease j.s))).not_ge
    cases k with
    | zero => omega
    | succ m =>
      have same := direction R inner (by omega) le_rfl gift
      subst dir
      have parent := gift.parent (j.table (Sprout.funds j)) (R.scan le_rfl)
      exact futureGrant R gift au time.2 (ih m (by omega) ((gift.prior.le.trans gift.latest).trans stop)
        (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using inner) parent (by omega))

theorem sightedInward (W : SightWindow (g:=g) j o a t) (aim : aimed j.s o x D 64)
    (early : a+6600000000*j.s.high ≤ v)
    (late : v+3200500*j.s.high ≤ a+9500000000*j.s.high)
    (held : ∀ z ∈ Set.Icc v (v+3200500*j.s.high), belonging j.A o x z) :
    joining (g:=g) j o x D v := by
  have bound : v+3200500*j.s.high ≤ a+11000000000*j.s.high :=
    late.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have cap : v+3200500*j.s.high ≤ a+14000000000*j.s.high :=
    bound.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have av := le_self_add.trans early
  have on : a ≤ v+3200500*j.s.high := av.trans le_self_add
  have L := aim.sightLane W le_rfl on cap
  have R := aim.next.sightLane W le_rfl on cap
  obtain ⟨c,atC,before,peer,_⟩ := meet L R av le_rfl le_rfl
    (fun z h => aim.notEnd (held z h)) held
  have paid := sightAnchor (n:=43) W (before.trans bound) aim peer (load_bound j.fields _)
  have ok : earned j.s a (43+1) ≤ v := by
    rw [earnedExact]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans early
  exact paid v ⟨ok,le_self_add.trans atC⟩ (held v ⟨le_rfl,le_self_add⟩)

theorem sightedOuter (W : SightWindow (g:=g) j o a t) (aim : aimed j.s o x D 200)
    (lo : a+6600000000*j.s.high ≤ v) (hi : v ≤ a+9500000000*j.s.high) :
    belonging j.A o x v := by
  have sector' : sector j.s o x D := aim
  obtain ⟨k,eq,on,_⟩ := aim
  have pos : k.toNat < j.s.Q := by unfold innerAddr at on; omega
  have here : x = pitch j o (edge j.s D (edge j.s D k.toNat)) := by
    have inv : edge j.s D (edge j.s D k.toNat) = k.toNat := by
      cases D <;> simp [edge]; omega
    simp only [inv,pitch,Nineteen.place,Int.toNat_of_nonneg on.1]
    exact eq
  rw [here] at sector' ⊢
  exact sightWings W lo hi D _ sector' (edgeInside _ pos D)

/-- Each sightedInward position costs only one marking interval of
right-end slack. There is no separate charge per physical read. -/
theorem sightSteps (W : SightWindow (g:=g) j o a t) (k : ℕ) (fit : k ≤ 136)
    (aim : aimed j.s o x D (200-k)) (lo : a+6600000000*j.s.high ≤ v)
    (hi : v+((k:Time)*3200500)*j.s.high ≤ a+9500000000*j.s.high) :
    belonging j.A o x v := by
  induction k generalizing x v with
  | zero => exact sightedOuter W aim lo (le_self_add.trans hi)
  | succ k ih =>
    by_cases ready : aimed j.s o x D 200
    · exact sightedOuter W ready lo (le_self_add.trans hi)
    have way : aimed j.s o (near j.A x (!D)) D (200-k) := by
      rw [show 200-k = 200-(k+1)+1 by omega]
      exact aim.prev ready
    have room : v+3200500*j.s.high+((k:Time)*3200500)*j.s.high ≤ a+9500000000*j.s.high := by
      convert hi using 1
      push_cast
      ring
    have h := (sightedInward W (way.less (by omega : 64 ≤ 200-k)) lo (le_self_add.trans room)
      (fun _ date => ih (by omega) way (lo.trans date.1)
        ((add_le_add_left date.2 _).trans room))).1
    have pos := opposite_pitch j x (!D)
    rw [Bool.not_not] at pos
    rwa [pos] at h

/-- All but 127 central positions are continuously occupied, and
each outside position agrees with its immediate sightedInward neighbor. -/
theorem sightSixtyFour : SightSixtyFour := by
  intro g j o x a t v D W lo hi way
  have room : v+3200500*j.s.high+((136:Time)*3200500)*j.s.high ≤ a+9500000000*j.s.high := by
    rw [add_assoc,←add_mul]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans hi
  have held (z : Time) (h : z ∈ Set.Icc v (v+3200500*j.s.high)) : belonging j.A o x z :=
    sightSteps W 136 le_rfl way (lo.trans h.1)
      (by push_cast; exact (add_le_add_left h.2 _).trans room)
  exact ⟨held _ ⟨le_rfl,le_self_add⟩,sightedInward W way lo (le_self_add.trans room) held⟩

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

