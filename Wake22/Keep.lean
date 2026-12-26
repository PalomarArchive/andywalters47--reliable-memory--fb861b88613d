module

public import Wake22.Program

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Wake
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


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Shoulder (digit)

open Stage.RecoveryWindow Spread Impact

/-- Preserve the value actually printed to Util as well as equality
    and nonvacancy. The only exclusion is an active program step at
    the protected site, with the actual input and output dates. -/
theorem keep (ed : Edition (g:=g) j e.x i a w e.v)
    (seed : (j.data (pitch j e.x i) w).kind.live ∧ (j.data (pitch j e.x i) w).kind ≠ .member)
    (B : Bool)
    (initial : digit j (pitch j e.x i) w Slot.hold B = digit j (pitch j e.x i) w Slot.util B)
    (quiet : ∀ q t, w ≤ q → t ≤ e.v → switch j.h (pitch j e.x i) t →
      PhysicalRead j.A (pitch j e.x i) q t → belonging j.A e.x (pitch j e.x i) q →
      j.s.compute ≤ posAge j (pitch j e.x i) q → posAge j (pitch j e.x i) q < limit j.s →
      (digit j (pitch j e.x i) t Slot.hold B ≠ digit j (pitch j e.x i) q Slot.hold B ∨
       digit j (pitch j e.x i) t Slot.util B ≠ digit j (pitch j e.x i) q Slot.util B) → False) :
    digit j (pitch j e.x i) e.v Slot.util B = digit j (pitch j e.x i) w Slot.util B := by
  have start := ed.stretch.stop
  let A := Ribbon.receiver305 g
  have aw : a ≤ w := le_self_add.trans ed.stretch.start.le
  let x := pitch j e.x i
  let rail := fun z : j.L.S => fun k => (Caller.bank A.frame j.n z).narrow (Slot.box k B)
  let I := fun z : j.L.S => (j.cell z).2.kind ≠ .vac ∧ rail z Slot.hold = rail z Slot.util ∧
    rail z Slot.util = rail (j.h x w) Slot.util
  have site : i < j.s.Q := by have := ed.right; unfold Twelve.center at *;omega
  have init : I (j.h x w) := ⟨seed.1.1,initial,rfl⟩
  suffices final : I (j.h x e.v) from final.2.2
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
  have atT : t ∈ Set.Ioc w e.v := ⟨after,finish⟩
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
    have hold := Twin.lateHold read liveAt alive former high B
    have util := savedStep (a:=A) read liveAt alive (.inr (.inl ⟨former,.inr high⟩)) B
    exact fail ⟨alive,hold.trans (old.2.1.trans util.symm),util.trans old.2.2⟩
  have safe := unexposed ed atT read late
  have date : q ∈ Set.Icc w e.v := ⟨late,qt.le.trans atT.2⟩
  by_cases member : (j.data x q).kind = .member
  · have live : (j.data x q).kind.live := by rw [member];trivial
    have new := (j.physical _ _ _ read.called).remains live
    have both : digit j x t Slot.hold B = digit j x q Slot.hold B ∧
        digit j x t Slot.util B = digit j x q Slot.util B := by
      by_cases on : j.s.compute ≤ posAge j x q ∧ posAge j x q < limit j.s
      · have same := quiet q t late finish fired read (longForeign ed date member) on.1 on.2
        exact ⟨Classical.byContradiction (fun ne => same (.inl ne)),
          Classical.byContradiction (fun ne => same (.inr ne))⟩
      exact memberStill e i B read member on old.2.1
    exact fail ⟨new,both.1.trans (old.2.1.trans both.2.symm),both.2.trans old.2.2⟩
  have hold := Twin.nonmember e ed atT late read liveAt member B
  by_cases lat : (j.data x q).kind = .latent
  · have new : (j.data x t).kind ≠ .vac := fun v => safe (.inl ⟨lat,v⟩)
    have util := savedStep (a:=A) read liveAt new (.inl lat) B
    exact fail ⟨new,hold.trans (old.2.1.trans util.symm),util.trans old.2.2⟩
  have live : (j.data x q).kind.live := ⟨liveAt,lat⟩
  have new := (j.physical _ _ _ read.called).remains live
  have util := outerPaid read live member safe (stillPaid ed date live member) B
  exact fail ⟨new,hold.trans (old.2.1.trans util.symm),util.trans old.2.2⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Wake
