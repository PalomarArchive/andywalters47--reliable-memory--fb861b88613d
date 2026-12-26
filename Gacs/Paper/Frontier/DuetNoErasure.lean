module

public import Gacs.Paper.Frontier.DuetBarrierRetreat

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

/-- The pitches near a protected bit have the color of the ballot. -/
theorem dyedAt {i : ℕ} {d : Bool} (mid : Stage.inside j.s i Curtain.radius)
    (mark : ∀ q ∈ Set.Icc a w, Cradle.Splice.Mark j o q d (lossJ j.s)) :
    ∀ x, Near j.s (pitch j o i) x 700 → ∀ v, a ≤ v → v ≤ w → (atCell j.A ⟨x,v⟩).color = d := by
  rintro x ⟨e,small,rfl⟩ v av vw
  have buffer : 703 ≤ Curtain.radius := by decide
  unfold Stage.inside at mid
  rw [abs_le] at small
  let l := ((i:ℤ)+e).toNat
  have cast : (l:ℤ) = (i:ℤ)+e := by unfold l;omega
  have eq : pitch j o i + e*j.s.B = pitch j o l := by
    unfold pitch Nineteen.place
    rw [cast]
    ring
  rw [eq]
  exact (mark v ⟨av,vw⟩ l (by omega)).2.2

theorem noErasure : NoErasure := by
  intro g j o a w t mask d clear floor ready stopW span voted row
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have early : a+j.s.high < a+2*j.s.high := by
    rw [two_mul,←add_assoc]
    exact lt_add_of_pos_right _ pos
  have start : a+2*j.s.high+j.s.high < w := by
    rw [add_assoc,←add_one_mul,show (2:Time)+1=3 by norm_num]
    refine lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _) ready
    norm_num
  have mark (q : Time) (range : q ∈ Set.Icc (a+2*j.s.high) w) :
      Cradle.Splice.Mark j o q d (lossJ j.s) := by
    intro k site
    have high := (voted k site).1
    have old := high.1 q (early.trans_le range.1) range.2
    exact ⟨old.1,old.2.1,high.2 q (early.trans_le range.1) range.2⟩
  have use := covered clear (floor.trans le_self_add) start stopW
    (span.trans (add_le_add_left le_self_add _)) mark

  have paint (f : Scalar.Symbols j.s) (away : Twenty.outside mask f.val)
      (k : Scalar.Bits j.s (Ribbon.receiver305 g).degree) :
      Dyed (g:=g) j d (pitch j o (Caller.offset j.s f k)) (a+2*j.s.high) w := by
    refine ⟨?_,?_⟩
    · rw [add_assoc,←add_mul]
      refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _) ready.le
      norm_num
    exact dyedAt (clear.2 f away k).1 mark

  intro f away k x τ window _ _ _ _ _ _ hole
  rcases offsetRange j.s (Ribbon.receiver305 g).scale (Ribbon.receiver305 g).width
      f k (clear.2 f away k).1 with ⟨left,right⟩

  obtain ⟨b,σ,wb,path⟩ := retreat (use f away k) (paint f away k) left ⟨window.1.le,window.2⟩ hole
  exact stop (use f away k) (paint f away k) left right row wb window.2 path

#print axioms noErasure

end Barrier

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

