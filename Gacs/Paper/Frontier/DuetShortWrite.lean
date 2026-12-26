module

public import Gacs.Paper.Frontier.DuetLastCone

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

theorem shortWrite (clear : FirstShield (g:=g) j o t scar)
    (init : j.startBirth) (birth : j.startNear o t) (cap : captures j.r j.h o t)
    (hit : hitAt j.s j.L j.h o 0 false y z) (short : t ≤ z+100000000*j.s.high)
    (floor : 2*j.s.high ≤ a) (ready : a+267*j.s.high < w)
    (date : w+20*j.s.high ≤ z) (stop : w ≤ t) (span : t ≤ a+reachSpan j.s)
    (voted : Cradle.Splice.Voted j o a w dye) :
    Letters (g:=g) j o t (inkAt j o w) scar := by
  have past : a+j.s.high < w := lt_of_le_of_lt (add_le_add_right
    (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 267)) _) ready
  have dry : Dry (g:=g) j o w := fun u le =>
    beforeDry birth hit ((add_le_add_left le _).trans date)
  obtain ⟨v,book,two⟩ := studio init dry past voted
  have shield := safeAt clear cap floor ready stop span voted
  have budget := span.trans (add_le_add_left (le_self_add.trans past.le) _)
  refine firstDelivered j clear ⟨v,w,_,book,rfl,two,stop,budget,?_⟩
  intro f outside k
  have start := floor.trans (le_self_add.trans past.le)
  refine ⟨⟨start,budget.trans_lt (add_lt_add_right (shortPoll g j) _),
    lastCone birth hit (clear.2 f outside k).2 start le_rfl budget short,?_⟩,shield f outside k⟩
  intro b site
  have m := ((voted b site).1.1 w past le_rfl).1
  exact ⟨m.live,m.former⟩

theorem sealedBank (init : j.startBirth) (birth : j.startNear o t) (cap : captures j.r j.h o t)
    (date : w+1833*(j.s.Q:Time)*j.s.high = t)
    (ready : a+267*j.s.high < w) (voted : Cradle.Splice.Voted j o a w dye) :
    ∃ b, 2*j.s.high ≤ b ∧ b+267*j.s.high < w ∧ t ≤ b+reachSpan j.s ∧
      Cradle.Splice.Voted j o b w dye := by
  have high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have lag := firstLag init birth cap
  have wide : 300*j.s.high ≤ (j.s.Q:Time)*j.s.high := by
    have := reach_modulus j.s
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast
      (show 300 ≤ j.s.Q by omega)) zero_le
  unfold reachSpan at lag
  rw [mul_assoc] at lag date
  obtain ⟨u,uu⟩ := exists_add_of_le (show 300*j.s.high ≤ w by
    rify at lag date high wide ⊢;linarith only [lag,date,high,wide])
  refine ⟨max a u,le_trans ?_ (le_max_right _ _),?_,?_,?_⟩
  · rify at lag date high wide uu ⊢;linarith only [lag,date,high,wide,uu]
  · rw [←max_add_add_right,max_lt_iff]
    exact ⟨ready,by rify at uu high ⊢;linarith only [uu,high]⟩
  · apply le_trans _ (add_le_add_left (le_max_right a u) _)
    unfold reachSpan
    rw [mul_assoc]
    rify at high wide date uu ⊢;linarith only [date,high,wide,uu]
  intro k site
  have p := voted k site
  have start := add_le_add_left (le_max_left a u) j.s.high
  exact ⟨⟨fun _ e => p.1.1 _ (start.trans_lt e),fun _ e => p.1.2 _ (start.trans_lt e)⟩,p.2⟩

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

