module

public import Gacs.Paper.Frontier.DuetTipsGoal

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

/-- A new mature intruder on the same address line would already
have displaced the observed member at the first occupation date. -/
theorem sweptEnds (dry : Dry (g:=g) j o t) (row : cohort j.r j.h o t)
    (owner : LastOwner (g:=g) j o x b t) (floor : 4*j.s.high < b)
    (date : b+oldLag j.s j.s.Q ≤ v) (done : v ≤ t)
    (base : Twelve.colony X (atCell j.A ⟨X,v⟩).toHead = o) :
    ¬Mature (atCell j.A ⟨X,v⟩) (15000000*j.s.Q) := by
  rcases le_total (b+1200*(j.s.Q:Time)*j.s.high) v with late|early
  · exact noRelapse dry (Sprout.stamped row (show 0 < j.s.Q by have := (stages j.s).1;omega))
      owner X v late done base
  intro old
  have fee : 2*j.s.high ≤ b :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans floor.le
  obtain ⟨a,eq⟩ := exists_add_of_le fee
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have warm : 2*j.s.high ≤ a := by rify at floor eq ⊢;linarith only [floor,eq]
  have paid : a+j.s.high < b := by rify at eq pos ⊢;linarith only [eq,pos]
  have span : v ≤ a+reachSpan j.s := by
    have bound : j.s.high ≤ (j.s.Q:Time)*j.s.high := le_mul_of_one_le_left zero_le
      (by exact_mod_cast (show 1 ≤ j.s.Q by have := (stages j.s).1;omega))
    unfold reachSpan
    rw [mul_assoc] at early ⊢
    rify at bound early eq pos ⊢
    linarith only [bound,early,eq,pos]
  have survey : Survey j o a v := fun k on => ⟨dry v done k on,warm,span⟩
  have sheet := oldSurvey j (Sprout.funds j) survey base old le_rfl paid date
  obtain ⟨k,ok,loc⟩ := Cradle.Splice.spot owner.1.1
  subst x
  exact (((sheet k ok).1 b paid le_rfl).1.former owner.1.1.2)

/-- The survey and the real physical call test supply both endpoints,
including the 120-site inward collar used by the absence bound. -/
theorem endSurvey (dry : Dry (g:=g) j o t) (row : cohort j.r j.h o t)
    (owner : LastOwner (g:=g) j o x b t) (floor : 4*j.s.high < b)
    (fromB : b+oldLag j.s j.s.Q ≤ u) (site : n < j.s.Q)
    (side : sector j.s o (pitch j o n) D) :
    Slices j.A o (pitch j o n) D u t := by
  intro a v early order done short
  have start : 2*j.s.high ≤ a :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans
      (floor.le.trans (le_self_add.trans (fromB.trans early)))
  have span : v ≤ a+reachSpan j.s := by
    refine short.trans (add_le_add_right ?_ _)
    unfold reachSpan
    apply mul_le_mul_of_nonneg_right _ zero_le
    exact_mod_cast (show 11000000000 ≤ 10000000*j.s.Q by have := reach_modulus j.s; omega)
  have area : Search j.s j.L j.h (pitch j o n) a v := ⟨dry v done n site,start,span⟩
  have near (i : ℕ) (hi : i ≤ 120) :
      25*|(Locus.ray j.s (pitch j o n) D).place i - pitch j o n| ≤ (j.s.next.B:ℤ) := by
    simp only [Locus.ray,add_sub_cancel_left,abs_mul,abs_of_nonneg (Int.natCast_nonneg i),abs_of_nonneg (Int.natCast_nonneg j.s.B)]
    have one : |sign D| = 1 := by cases D <;> decide
    rw [one,mul_one,(limits j.s).1,Nat.cast_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by have := reach_modulus j.s;omega) (by positivity)
  refine ⟨side,order,short,?_,?_,?_⟩
  · exact fun i hi => strip_scan (r:=j.r) (c:=j.c) (M:=j.M)
      rfl rfl rfl rfl j.ground area.dry start span _ (near i hi)
  · exact fun i hi q r => j.see area (near i hi) r.1 r.2
  intro i _ z range y home
  exact sweptEnds dry row owner floor (fromB.trans (early.trans (le_self_add.trans range.1)))
    (range.2.trans done) home

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

