module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactBallot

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


namespace Impact
open Seventeen.Locus
variable {O : ℤ} {D : Bool}

/-- A post-strike observation need only pay for itself.
The whole interval need not fit inside one lookback. -/
theorem viewAfter (birth : j.startNear o t) (hit : hitAt j.s j.L j.h o 0 false y z)
    (after : z+20*j.s.high ≤ u) (stop : u ≤ t) (site : i < j.s.Q) :
    viewed j.A (pitch j o i) u := by
  have paid := post birth hit stop after le_self_add
  exact (paid.check i site _ (by simp)).2 _ ⟨le_rfl,le_rfl⟩

theorem afterPair {v₀ : Time} (birth : j.startNear o q)
    (hit : hitAt j.s j.L j.h o 0 false y z)
    (after : z+20*j.s.high ≤ u) (endAt : v₀ ≤ q)
    (row : Wing.Band j o u v₀ dye l) :
    ∀ i, i+1 < j.s.Q → ∀ t, u+268*j.s.high ≤ t → t ≤ v₀ →
    let l := tickAt j (pitch j o i) t
    let h := tickAt j (pitch j o (i+1)) t
    (Rain.base j.s + 5 ≤ l ∨ Rain.base j.s + 5 ≤ h) →
    l ≤ h+1 ∧ h ≤ l+1 := by
  intro i next t lag stop
  have funds := Sprout.funds j
  obtain ⟨w,h⟩ := exists_add_of_le (le_add_self.trans lag : 268*j.s.high ≤ t)
  rw [add_comm] at h
  have late : u ≤ w := le_of_add_le_add_right (lag.trans h.le)
  have cover := post birth hit (stop.trans endAt) (after.trans late)
    (h.le.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans
      (shortSpan j))))
  have gap : w+267*j.s.high < t := by
    conv => rhs;rw [h]
    have nz : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) nz) _
  have monitor (k : ℕ) (loc : k < j.s.Q) : Watched j (pitch j o k) o w t := by
    obtain ⟨c,reads⟩ := cover.site (l:=k) (by unfold innerAddr;omega)
    have bound := cover.span
    refine ⟨?_,c,reads,bound⟩
    intro v first done
    have past := late.trans (le_self_add.trans first.le)
    obtain ⟨m,addr,_⟩ := row.live v ⟨past,done.trans stop⟩ k loc
    exact ⟨m,addr,c.lifetime (z':=⟨pitch j o k,t⟩) done
      (fun q time => (row.live q ⟨past.trans time.1,time.2.trans stop⟩ k loc).1.live)
      first le_rfl (reads v ⟨le_self_add.trans first.le,done⟩) bound⟩
  obtain ⟨left,right⟩ := skew j funds next (monitor i (by omega)) (monitor _ next) gap le_rfl
  dsimp only [tickAt,Rain.clock]
  intro above
  omega

theorem afterSync (birth : j.startNear o t)
    (hit : hitAt j.s j.L j.h o 0 false y z)
    (after : z+20*j.s.high ≤ u) (endAt : w ≤ t)
    (row : Wing.Band j o u w dye l) :
    Wing.Sync (a:=Ribbon.receiver305 g) j o u w l := by
  intro i site t here k lo _ born d h backward target
  change i < j.s.Q at site
  change j.s.Q ≤ k at lo
  change tickAt j (pitch j o i) t = Rain.turn j.s l + k at born
  have lag := Wing.long (Ribbon.receiver305 g) j row i site t here ((Nat.add_le_add_left lo _).trans born.ge)
  have big : Rain.base j.s + 5 ≤ Rain.turn j.s l + k := by have := (stages j.s).1;have := (extent j.s l).1;omega
  cases d
  · have pos := backward rfl
    have lim : i-1+1 = i := by omega
    have step := afterPair birth hit after endAt row (i-1) (by omega) t lag here.2
    rw [lim,born] at step
    exact (step (.inr big)).symm
  have step := afterPair birth hit after endAt row i target t lag here.2
  rw [born] at step
  exact step (.inl big)
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

