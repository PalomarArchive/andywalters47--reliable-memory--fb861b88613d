module

public import Twin22.Install
public import Twin22.Member

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Twin
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}

open Shoulder (digit)
variable {e : j.New} {d : Bool}

open Stage.RecoveryWindow Spread Impact

/-- Stop at the proposed unequal input, even when the enclosing
    Edition lasts longer. Preserve nonvacancy and equality together. -/
theorem retainPair (ed : Edition (g:=g) j e.x i a w e.v)
    (seed : (j.data (pitch j e.x i) w).kind.live ∧ (j.data (pitch j e.x i) w).kind ≠ .member)
    (start : w ≤ h) (stop : h ≤ e.v) (B : Bool)
    (initial : digit j (pitch j e.x i) w Slot.hold B = digit j (pitch j e.x i) w Slot.util B)
    (bound : ∀ q ∈ Set.Icc w h, belonging j.A e.x (pitch j e.x i) q →
      let age := posAge j (pitch j e.x i) q
      min age (j.s.U-age) ≤ 100000000*j.s.Q) :
    digit j (pitch j e.x i) h Slot.hold B = digit j (pitch j e.x i) h Slot.util B := by
  let A := Ribbon.receiver305 g
  have aw : a ≤ w := le_self_add.trans ed.stretch.start.le
  let x := pitch j e.x i
  let rail := fun z : j.L.S => fun k => (Caller.bank A.frame j.n z).narrow (Slot.box k B)
  let I := fun z : j.L.S => (j.cell z).2.kind ≠ .vac ∧ rail z Slot.hold = rail z Slot.util
  have site : i < j.s.Q := by have := ed.right; unfold Twelve.center at *;omega
  have init : I (j.h x w) := ⟨seed.1.1,initial⟩
  suffices final : I (j.h x h) from final.2
  by_contra lost
  obtain ⟨t,after,finish,fired,fail,good⟩ := Seventeen.firstExit
    (x:=x) (P:=I) j.ground.regular.right j.ground.regular.finite start init lost
  have seen := (ed.stretch.sc x ⟨0,by simp,by simp [x]⟩).2.1 t ⟨aw.trans after.le,finish.trans stop⟩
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
  have atT : t ∈ Set.Ioc w e.v := ⟨after,finish.trans stop⟩
  have liveAt : (j.data x q).kind ≠ .vac := old.1
  rcases le_total q w with early|late
  · have state : j.data x w = j.data x q :=
      congrArg (fun c => (j.cell c).2) (read.held w early after)
    have live : (j.data x q).kind.live := state ▸ seed.1
    have alive := (j.physical _ _ _ read.called).remains live
    have former : (j.data x q).kind ≠ .member := state ▸ seed.2
    have high : Rain.base j.s+8000*j.s.Q ≤ posAge j x q := by
      change Rain.base j.s+8000*j.s.Q ≤ (j.data x q).core.val.age.val
      rw [←state]
      exact ed.poll i site
    have hold := lateHold read liveAt alive former high B
    have util := savedStep (a:=A) read liveAt alive (.inr (.inl ⟨former,.inr high⟩)) B
    exact fail ⟨alive,hold.trans (old.2.trans util.symm)⟩
  have safe := unexposed ed atT read late
  have date : q ∈ Set.Icc w e.v := ⟨late,qt.le.trans atT.2⟩
  by_cases member : (j.data x q).kind = .member
  · have live : (j.data x q).kind.live := by rw [member];trivial
    have new := (j.physical _ _ _ read.called).remains live
    have low := bound q ⟨late,qt.le.trans finish⟩ (longForeign ed date member)
    exact fail ⟨new,memberPair e i B read member low old.2⟩
  have hold := nonmember e ed atT late read liveAt member B
  by_cases lat : (j.data x q).kind = .latent
  · have new : (j.data x t).kind ≠ .vac := fun v => safe (.inl ⟨lat,v⟩)
    have util := savedStep (a:=A) read liveAt new (.inl lat) B
    exact fail ⟨new,hold.trans (old.2.trans util.symm)⟩
  have live : (j.data x q).kind.live := ⟨liveAt,lat⟩
  have new := (j.physical _ _ _ read.called).remains live
  have util := outerPaid read live member safe (stillPaid ed date live member) B
  exact fail ⟨new,hold.trans (old.2.trans util.symm)⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Twin
