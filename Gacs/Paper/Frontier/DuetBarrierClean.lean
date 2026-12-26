module

public import Gacs.Paper.Frontier.DuetBarrierBand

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

/-- One blocked pitch at the start excludes mature nonmember
stock throughout the later paid collar, in both directions. -/
theorem Trail.clean (path : Trail (g:=g) j dye X p q ρ) (block : Band (g:=g) j dye o X a w t)
    (late : w < p) {k : ℕ} (cnt : k ≤ 240)
    (past : p+127920*j.s.high ≤ z) (done : z ≤ t)
    (base : Twelve.colony ((ray j.s X true).place k)
      (atCell j.A ⟨(ray j.s X true).place k,z⟩).toHead = o) :
    ¬Mature (atCell j.A ⟨(ray j.s X true).place k,z⟩) (15000000*j.s.Q) := by
  intro stock
  have early := block.mark.trans late
  let R := Locus.ray j.s X true
  let Y := R.place (ρ p)
  have r := (path.range p ⟨le_rfl,path.order⟩).2
  obtain ⟨n,D,e⟩ := Frontier.signed_reach (k:ℤ) (ρ p)
  have size : n ≤ 240 := by cases D <;> simp [sign] at e <;> omega
  obtain ⟨g₀,eq,inner,_⟩ := block.zones (ρ p) (by omega)
  have approach₀ : Locus.Approach j.A o (R.place k) Y z D n := by
    have loc : Y = R.place k + ((n:ℤ)*sign D)*j.s.B := by
      change X + ((ρ p:ℤ)*sign true)*j.s.B =
        X+((k:ℤ)*sign true)*j.s.B+((n:ℤ)*sign D)*j.s.B
      rw [←e]
      simp only [sign,ite_true]
      ring
    refine ⟨base,loc,?_⟩
    have first : R.place k - Locus.residue j.A (R.place k) z*j.s.B = o := base
    change Y = _ at eq
    suffices same : Locus.residue j.A (R.place k) z+(n:ℤ)*sign D = g₀ from same.symm ▸ inner
    apply mul_right_cancel₀ (show (j.s.B:ℤ) ≠ 0 by exact_mod_cast (limits j.s).2.1.ne')
    rw [add_mul]
    linarith only [first,loc,eq]
  have sight : Sight j.A Y D n a t := by
    intro i l
    apply block.outside
    refine ⟨(ρ p:ℤ)-(i:ℤ)*sign D,?_,?_⟩
    · cases D <;> simp only [sign,ite_true,Bool.false_eq_true,ite_false] <;>
        exact abs_le.mpr ⟨by omega,by omega⟩
    simp only [Y,R,Locus.ray,sign,ite_true]
    ring
  have view : Sight j.A Y D n a z := by
    intro i l
    exact ⟨(sight i l).1.short done,fun _ e => (sight i l).2 _ ⟨e.1,e.2.trans done⟩⟩
  have room : 15000000*j.s.Q+1203*n+15000000*j.s.Q ≤ lossJ j.s := by
    have := (Twelve.stages j.s).1
    unfold lossJ budgetJ
    rw [show attribUnits=846302829 by decide]
    omega
  have wait : p+oldLag j.s n ≤ z := by
    apply le_trans _ past
    unfold oldLag
    rw [←mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show n*533 ≤ 127920 by omega)) zero_le) _
  have ink := Cradle.Splice.bank (Cradle.Splice.fixed j) (j.table (Sprout.funds j)) j.orders
    (realClock j) (actualPurge j) view (block.span k cnt z done base stock) approach₀ stock room early wait le_rfl
  exact firstDead (path.blocked _ ⟨le_rfl,path.order⟩) ⟨(ink.1 p early le_rfl).1.live,
    (ink.2 p early le_rfl).trans ((ink.2 w block.mark late.le).symm.trans (block.tone _ (by omega)))⟩

end Barrier

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

