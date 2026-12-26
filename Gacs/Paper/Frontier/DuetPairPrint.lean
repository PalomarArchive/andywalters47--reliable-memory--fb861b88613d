module

public import Gacs.Paper.Frontier.DuetCleanColumn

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

theorem pairPrint : PairPrint := by
  intro g j o y t z v r mask clear init birth cap hit fee floor span warm endAt
  have past : v+j.s.high < r := lt_of_le_of_lt (add_le_add_right
    (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 267)) _) warm
  rcases pairRun init birth cap hit fee floor span warm endAt with
    old|⟨w,d,berth,pre,post,late,l,m,ne,cases⟩
  · exact .inl old
  refine .inr ⟨w,d,berth,pre,post,late,?_⟩
  have size := (stages j.s).1
  have endW : w ≤ t := le_self_add.trans berth.le
  have last : z+288*j.s.high ≤ w := by
    have units : 3*j.s.high ≤ (j.s.Q:Time)*j.s.high :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show 3 ≤ j.s.Q by omega)) zero_le
    rw [mul_assoc] at fee berth
    have pos := NNReal.coe_nonneg j.s.high
    rify at fee berth units ⊢
    linarith only [fee,berth,units,pos]
  have wz : z ≤ w := le_self_add.trans last
  have rz : r ≤ z := le_self_add.trans endAt.le
  have vz := (le_self_add.trans past.le).trans rz
  have rw₀ := rz.trans wz
  have vw := endW.trans span
  have postWarm : z+20*j.s.high+267*j.s.high < z+288*j.s.high := by
    rw [add_assoc,←add_mul]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num)
      ((limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1)) _
  have ready : z+20*j.s.high+j.s.high < w :=
    (add_le_add_right (le_mul_of_one_le_left zero_le
      (by norm_num : (1:Time) ≤ 267)) _).trans_lt (postWarm.trans_le last)
  have sheet : Cradle.Splice.Voted j o (z+20*j.s.high) w d := fun k site =>
    ⟨post k site,late k site⟩

  have postPaid := paidBirth birth hit (a:=z+20*j.s.high) le_rfl
    (span.trans (add_le_add_left (vz.trans le_self_add) _))
  have later (i : ℕ) (site : i < j.s.Q) :
      Cradle.Splice.Watched j (pitch j o i) o (z+20*j.s.high) w := by
    obtain ⟨col,seen⟩ := (postPaid.short endW).check i site (pitch j o i) (by simp)
    exact ⟨(post i site).1,col,seen,(postPaid.short endW).span⟩
  have earlier (i : ℕ) (site : i < j.s.Q) :
      Cradle.Splice.Watched j (pitch j o i) o v r := by
    have bound : r+20*j.s.high ≤ z :=
      (add_le_add_right (mul_le_mul_of_nonneg_right
        (by norm_num : (20:Time) ≤ 40000) zero_le) _).trans endAt.le
    obtain ⟨col,seen⟩ := sideColumn birth hit floor (rw₀.trans endW) i site (.inl bound)
    exact ⟨(pre i site).1,col,seen,rw₀.trans vw⟩
  intro f away k
  let A := Ribbon.receiver305 g
  let i := Scalar.index j.s f.val k.val
  have site : i < j.s.Q := Scalar.inside A.scale f k
  have mid : Stage.inside j.s i Curtain.radius := (clear.2 f away k).1
  have safe : j.cleanStrip o i Curtain.radius 0 t := (clear.2 f away k).2
  have thread := throughColumn sheet ready i site vw (cleanColumn mid safe floor endW)
  have same : inkAt j o r = inkAt j o w := by
    obtain ⟨_,_,⟨link⟩⟩ := thread.1 r past rw₀
    exact crossTone (Gap15.affordable (room_of_width j.s (Assembly.receiver.room g)))
      earlier later warm (postWarm.trans_le last) site link
  have applied (p : Fin 3) (use : p = l ∨ p = m) :
      ∃ a, Strand.Prepared (a:=A) j o w d i p a := by
    rcases cases p use with ⟨a,band,sync⟩|⟨band,sync⟩
    · refine ⟨a,⟨band.inside.trans_le rw₀,?_,(cleanColumn mid safe band.floor endW).2,
        band.low i site,late i site⟩,r,band,sync,same⟩
      intro τ here
      rcases le_total τ r with before|after
      · exact band.live τ ⟨here.1,before⟩ i site
      obtain ⟨h,eq,_⟩ := thread.1 τ (past.trans_le after) here.2
      exact ⟨h,eq,thread.2 τ (past.trans_le after) here.2⟩
    exact ⟨_,⟨band.inside,fun τ here => band.live τ here i site,band.clear i site,
      band.low i site,late i site⟩,w,band,sync,rfl⟩
  obtain ⟨a,one⟩ := applied l (.inl rfl)
  obtain ⟨b,two⟩ := applied m (.inr rfl)
  rcases le_total b a with before|after
  · exact Strand.finish (a:=A) f k ne before one two
  exact Strand.finish (a:=A) f k ne.symm after two one

#print axioms pairPrint

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

