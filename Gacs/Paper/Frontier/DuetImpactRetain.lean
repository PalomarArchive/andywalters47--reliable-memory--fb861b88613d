module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactPay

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

/-- Localize the storage induction to the addresses outside the
two reserved error intervals. The only excluded writer left
by the physical history is a member of the correct colony. -/
theorem localHold (ed : Edition (g:=g) j o i a w t)
    (seed : (j.data (pitch j o i) w).kind.live ∧ (j.data (pitch j o i) w).kind ≠ .member)
    (young : ∀ v ∈ Set.Ioc w t, switch j.h (pitch j o i) v →
      ∀ p, w ≤ p → PhysicalRead j.A (pitch j o i) p v → p+j.s.low/4 ≤ v →
      belonging j.A o (pitch j o i) p → posAge j (pitch j o i) p < j.s.compute) (B : Bool) :
    (Caller.bank (Ribbon.receiver305 g).frame j.n (j.h (pitch j o i) t)).narrow
      (Slot.box Slot.util B) =
    (Caller.bank (Ribbon.receiver305 g).frame j.n (j.h (pitch j o i) w)).narrow
      (Slot.box Slot.util B) := by
  let A := Ribbon.receiver305 g
  let h := t
  have start := ed.stretch.stop
  have aw : a ≤ w := le_self_add.trans ed.stretch.start.le
  let x := pitch j o i
  let rail := fun z : j.L.S => (Caller.bank A.frame j.n z).narrow (Slot.box Slot.util B)
  let I := fun z : j.L.S => (j.cell z).2.kind ≠ .vac ∧ rail z = rail (j.h x w)
  have site : i < j.s.Q := by have := ed.right; unfold Twelve.center at *;omega
  have init : I (j.h x w) := ⟨seed.1.1,rfl⟩
  suffices final : I (j.h x h) from final.2
  by_contra lost
  obtain ⟨t,after,finish,fired,fail,good⟩ := Seventeen.firstExit
    (x:=x) (P:=I) j.ground.regular.right j.ground.regular.finite start init lost
  have seen := (ed.stretch.sc x ⟨0,by simp,by simp [x]⟩).2.1 t ⟨aw.trans after.le,finish⟩
  have vis := (seen t le_rfl (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))).2
  obtain ⟨z,atZ,interval,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt after) fired
  have eq : j.h x (max w z) = j.h x z :=
    throughout j.ground.regular.right interval (le_max_right _ _) (max_lt after interval.1)
  have prev : I (j.h x z) := eq ▸ good _ (le_max_left _ _) (max_lt after interval.1)
  have occupied : j.M.L.present (j.h x z) := (A.design.present _ _).mpr prev.1
  obtain ⟨q,zq,lag,short,same,call⟩ := observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite atZ interval occupied vis
  change j.h x q = j.h x z at same
  have qt : q < t := (lt_add_of_pos_right _ (div_pos j.M.P.pos (by norm_num) :
    0 < j.M.P.lower/4)).trans_le lag
  have read : PhysicalRead j.A x q t := by
    refine ⟨qt,short,call,fun _ l r => (throughout j.ground.regular.right interval
      (zq.le.trans l) r).trans same.symm,?_⟩
    exact fun j p z q => z.not_ge (interval.2.2 j (zq.trans p) q)
  have old : I (j.h x q) := same.symm ▸ prev
  have atT : t ∈ Set.Ioc w h := ⟨after,finish⟩
  have liveAt : (j.data x q).kind ≠ .vac := old.1
  suffices stay : (j.data x t).kind ≠ .vac ∧ rail (j.h x t) = rail (j.h x q) from
    fail ⟨stay.1,stay.2.trans old.2⟩
  rcases le_total q w with early|late
  · have state : j.data x w = j.data x q :=
      congrArg (fun c => (j.cell c).2) (read.held w early after)
    have live : (j.data x q).kind.live := state ▸ seed.1
    have alive := (j.physical _ _ _ read.called).remains live
    refine ⟨alive,savedStep (a:=A) read liveAt alive ?_ B⟩
    change Settled (j.data x q)
    rw [←state]
    exact .inr (.inl ⟨seed.2,.inr (ed.poll i site)⟩)
  have safe := unexposed ed atT read late
  by_cases lat : (j.data x q).kind = .latent
  · have new : (j.data x t).kind ≠ .vac := fun v => safe (.inl ⟨lat,v⟩)
    exact ⟨new,savedStep (a:=A) read liveAt new (.inl lat) B⟩
  have live : (j.data x q).kind.live := ⟨liveAt,lat⟩
  have new := (j.physical _ _ _ read.called).remains live
  refine ⟨new,?_⟩
  have date : q ∈ Set.Icc w h := ⟨late,qt.le.trans finish⟩
  by_cases member : (j.data x q).kind = .member
  · have paid := young t atT fired q late read lag (longForeign ed date member)
    exact savedStep (a:=A) read liveAt new (.inr (.inr ⟨member,paid⟩)) B
  exact outerPaid read live member safe (stillPaid ed date live member) B
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

