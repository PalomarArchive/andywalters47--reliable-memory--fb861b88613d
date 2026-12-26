module

public import Gacs.Paper.Frontier.DuetBeforeRun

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
theorem pairRun : PairRun := by
  intro g j o y t z v r init birth cap hit fee floor span warm endAt
  have past : v+j.s.high < r := lt_of_le_of_lt (add_le_add_right
    (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 267)) _) warm
  rcases twoCuts birth cap hit fee floor span warm endAt with old|⟨w,d,berth,pre,post,late,l,m,ne,cases⟩
  · exact .inl old
  refine .inr ⟨w,d,berth,pre,post,late,l,m,ne,?_⟩
  intro p choice
  rcases cases p choice with prior|laterCase
  · apply Or.inl
    have gap : r+20*j.s.high ≤ z := (add_le_add_right (mul_le_mul_of_nonneg_right
      (by norm_num : (20:Time) ≤ 40000) zero_le) _).trans endAt.le
    have stop := (le_self_add.trans endAt.le).trans ((le_self_add.trans fee.le) : z ≤ t)
    exact beforeRun init birth hit gap stop past pre prior
  apply Or.inr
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

  have paid := postPaid.short endW
  have enough := Gap15.affordable (room_of_width j.s (Assembly.receiver.room g))
  have begin : z+20*j.s.high+j.s.high < z+288*j.s.high :=
    (add_le_add_right (le_mul_of_one_le_left zero_le
      (by norm_num : (1:Time) ≤ 267)) _).trans_lt postWarm
  constructor
  · refine ⟨lt_of_le_of_ne last ?_,paid.ready.trans (le_self_add.trans begin.le),?_,?_,laterCase,?_⟩
    · intro eq
      have lo := laterCase 0 (by omega)
      have hi := late 0 (by omega)
      have limit := (extent j.s p).2
      rw [eq] at lo
      unfold Duet.launch at lo
      unfold Rain.turn Rain.width at limit
      omega
    · intro τ here i site
      have old := begin.trans_le here.1
      obtain ⟨h,eq,_⟩ := (post i site).1 τ old here.2
      exact ⟨h,eq,(post i site).2 τ old here.2⟩
    · intro i site τ here
      exact (later i site).reads τ ⟨le_self_add.trans (begin.le.trans here.1),here.2⟩
    · intro i site
      have limit := (extent j.s p).2
      unfold Rain.turn Rain.width at limit
      unfold Duet.commit Duet.launch
      have := late i site
      omega
  have pairAt (i) (site : i+1 < j.s.Q) (τ : Time) (here : τ ∈ Set.Icc (z+288*j.s.high) w) :=
    Cradle.Splice.skew j enough site (later i (by omega)) (later _ site)
      (postWarm.trans_le here.1) here.2
  intro i site τ here k lo _ born d h backward target
  have floor₀ := (extent j.s p).1
  change i < j.s.Q at site
  change j.s.Q ≤ k at lo
  have pair (n : ℕ) (on : n+1 < j.s.Q) :
      (Rain.base j.s + 5 ≤ tickAt j (pitch j o n) τ ∨
       Rain.base j.s + 5 ≤ tickAt j (pitch j o (n+1)) τ) →
      tickAt j (pitch j o n) τ ≤ tickAt j (pitch j o (n+1)) τ + 1 ∧
      tickAt j (pitch j o (n+1)) τ ≤ tickAt j (pitch j o n) τ + 1 := by
    obtain ⟨left,right⟩ := pairAt n on τ here
    dsimp only [tickAt,Rain.clock]
    omega
  have big : Rain.base j.s + 5 ≤ tickAt j (pitch j o i) τ := by
    change tickAt j (pitch j o i) τ = Rain.turn j.s p + k at born
    omega
  rw [←born]
  cases d
  · have pos := backward rfl
    have step := pair (i-1) (by omega)
    rw [show i-1+1=i by omega] at step
    exact (step (.inr big)).symm
  exact pair i target (.inl big)

#print axioms pairRun

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

