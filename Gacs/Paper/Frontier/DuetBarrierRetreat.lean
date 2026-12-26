module

public import Gacs.Paper.Frontier.DuetBarrierThread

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
open Fifteen Seventeen
namespace Ridge
variable {x X O Y : ℤ} {D : Bool} {p q : Time}

namespace Barrier
variable {n m : ℕ} {l r : Time}

variable {ρ : Time → ℕ}

/-- Every backwards hop consumes at least a quarter lower dwell.
Hence a vacancy at the centre reaches one edge in finite time. -/
theorem find (X : ℤ) (guard : ∀ k : ℕ, 1 < k → k < 87 →
    let y := (ray j.s X true).place k
    Seventeen.Locus.Column j.A y a t ∧ (∀ u ∈ Set.Icc a t, viewed j.A y u) ∧
      (j.data y w).kind.live ∧ (atCell j.A ⟨y,w⟩).color = dye)
    (early : a+j.s.high < w) (finish : q ≤ t)
    (n : ℕ) (limit : p < (n:Time)*(j.s.low/4))
    (run : Thread (g:=g) j dye X p q ρ) (date : w < p) :
    ∃ u σ, w < u ∧ Trail (g:=g) j dye X u q σ := by
  induction n generalizing p ρ with
  | zero => simp at limit
  | succ n ih =>
    have range := run.range p ⟨le_rfl,run.order⟩
    by_cases endAt : ρ p = 1 ∨ ρ p = 87
    · exact ⟨p,ρ,date,run.order,⟨endAt,run.last⟩,run.range,run.blocked,run.cross⟩
    have mid : 1 < ρ p ∧ ρ p < 87 := by omega
    obtain ⟨c,see,live,tone⟩ := guard _ mid.1 mid.2
    obtain ⟨u,d,start,lag,hole,block⟩ := follow c see early live tone
      ⟨date.le,run.order.trans finish⟩ run.first
    have pos : 0 < j.s.low/4 := div_pos (limits j.s).2.2.1 (by norm_num)
    have decrease : u < n*(j.s.low/4) := by
      rw [Nat.cast_succ,add_mul,one_mul] at limit
      exact lt_of_add_lt_add_right (lag.trans_lt limit)
    obtain ⟨k,near,eq⟩ : ∃ k, (k = ρ p + 1 ∨ k+1 = ρ p) ∧
        Gap15.near j.A ((ray j.s X true).place (ρ p)) d =
          (ray j.s X true).place k := by
      cases d
      · refine ⟨ρ p - 1,.inr (by omega),?_⟩
        change Ten.shift _ false j.s.B = _
        simp only [Ten.shift,ite_true,Bool.false_eq_true,ite_false,Locus.ray,
          Nat.cast_sub (by omega : 1 ≤ ρ p),Nat.cast_one,sign]
        ring
      exact ⟨ρ p+1,.inl rfl,Sprout.more j X true _⟩
    rw [eq] at hole
    obtain ⟨σ,next⟩ := run.extend mid ((lt_add_of_pos_right _ pos).trans_le lag) near hole block
    exact ih decrease next start

theorem retreatAll :
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {i : ℕ} {a w t q : Time} {dye : Bool},
    Aisle (g:=g) j o (pitch j o i) a w t → Dyed (g:=g) j dye (pitch j o i) a w → 700 < i →
    q ∈ Set.Icc w t → (j.data (pitch j o i) q).kind = .vac →
    ∃ p ρ, w < p ∧ Trail (g:=g) j dye (pitch j o (i-44)) p q ρ := by
  intro g j o i a w t q dye patch paint left date gone
  let X := pitch j o (i-44)
  have shift : X+44*j.s.B = pitch j o i := by
    unfold X pitch Nineteen.place
    rw [Nat.cast_sub (by omega : 44 ≤ i)]
    push_cast;ring
  have eq : (Locus.ray j.s X true).place 44 = pitch j o i := by
    simpa [Locus.ray,sign] using shift
  have wing (k : ℕ) (l : 1 < k) (r : k < 87) :
      Near j.s (pitch j o i) ((Locus.ray j.s X true).place k) 700 := (by
      refine ⟨(k:ℤ)-44,abs_le.mpr ⟨by omega,by omega⟩,?_⟩
      rw [←shift];simp [Locus.ray,sign];ring)
  have col (k : ℕ) (l : 1 < k) (r : k < 87) := patch.sc _ (wing k l r)
  have pos : 0 < j.s.low/4 := div_pos (limits j.s).2.2.1 (by norm_num)
  obtain ⟨n,lim⟩ := exists_nat_gt (q/(j.s.low/4))
  rw [div_lt_iff₀ pos] at lim
  have vac : (j.data ((Locus.ray j.s X true).place 44) q).kind = .vac := eq ▸ gone
  refine find X (fun k l r => ⟨(col k l r).1,(col k l r).2.1,
    (col k l r).2.2.1 w ⟨le_self_add.trans patch.start.le,le_rfl⟩,
    paint.hue _ (wing k l r) w (le_self_add.trans patch.start.le) le_rfl⟩) patch.start date.2
    n lim (ρ:=fun _ => 44) ⟨le_rfl,.inl vac,rfl,fun _ _ => by decide,?_,?_⟩ ?_
  · intro u h
    obtain rfl := le_antisymm h.2 h.1
    exact ⟨_,le_rfl,.inl vac,fun _ k => (k.2.not_ge k.1).elim⟩
  · intro l r _ lr _ k h
    exact ⟨l,⟨le_rfl,lr⟩,by omega⟩
  · exact date.1.lt_of_ne fun e => (patch.sc _ ⟨0,by norm_num,by simp [Cradle.Splice.pitch,Nineteen.place]⟩).2.2.1 w
      ⟨le_self_add.trans patch.start.le,le_rfl⟩ |>.1 (e.symm ▸ gone)

theorem retreat : Retreat := by
  intro g j o i a w t q dye patch paint
  exact retreatAll (shorten patch paint) paint

#print axioms retreat

end Barrier

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

