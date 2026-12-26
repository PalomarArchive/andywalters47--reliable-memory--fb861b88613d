module

public import Wait.Alike
public import Soundings23.Row
public import Soundings23.Panel23
public import Soundings23.Double

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Soundings
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4800
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}
  {init : j.startBirth} {a : Row j e} {c w U : Time}

open Harbor

namespace Slot
variable (p : Slot a init)

/-- Absence of the short and mismatched exceptions tests the *same* flight
against two independently obtained active member observations. -/
theorem permission (old : Prior a) (good : ¬Exception j init e) :
    a.z+2000*halfRead j.s ≤ p.s.summit ∧
    (j.U.Tr p.f.vote.arg).1.approval a.d = true ∧
    (j.U.Tr p.f.vote.arg).1.core.val.color = e.read.2.1.core.val.color := by
  have after : a.z+2000*halfRead j.s ≤ p.s.summit :=
    le_of_not_gt fun lt => good ⟨a,.inr ⟨old,p,.inl lt⟩⟩
  have dry : j.clearBand p.p.y (a.z+18*j.s.high) a.T := by rw [p.home];exact a.dry
  have mem : belonging j.A p.p.y a.y a.T := by rw [p.home];exact a.mem
  have prev : ∀ c, a.z+21*j.s.high ≤ c → c+3*j.s.high ≤ a.T → ¬captures j.r j.h p.p.y c := by
    rw [p.home]
    exact fun c left right => a.last c left (le_self_add.trans right) (right.trans a.signal.1.le)
  have owners : ∀ X b, LastOwner (g:=g) j p.p.y X b a.T → b < a.z+2000018*j.s.high := by
    rw [p.home];exact a.owners
  have both := Thrust.bothBefore init p.p p.s p.first after dry mem prev owners
    a.offset a.signal.2.2.2.1 a.d (j.data a.y a.T).core.val.color a.signal.2.2.2.2.1 rfl
  rw [p.home] at both
  have no : ¬Mismatch a p := fun m => good ⟨a,.inr ⟨old,p,.inr m⟩⟩
  have yes : (j.U.Tr p.f.vote.arg).1.approval a.d = true := by
    cases h : (j.U.Tr p.f.vote.arg).1.approval a.d with
    | false => exact (no ⟨after,both.1,both.2,.inl h⟩).elim
    | true => rfl
  have hue : (j.data a.y a.T).core.val.color = (j.U.Tr p.f.vote.arg).1.core.val.color :=
    Classical.byContradiction fun h => no ⟨after,both.1,both.2,.inr ⟨yes,h⟩⟩
  exact ⟨after,yes,hue.symm.trans a.signal.2.2.2.2.2⟩

theorem answer (old : Prior a) (good : ¬Exception j init e) :
    a.z+2000*halfRead j.s ≤ p.s.summit ∧
    signaled j e (!a.d) (Wings.word (g:=g) j a.o p.p.u) ∧
    ∀ w : j.U.S, w.2 = j.U.Tr p.f.vote.arg → signaled j e (!a.d) w := by
  obtain ⟨after,yes,hue⟩ := p.permission old good
  have act := executedReal (j:=j) p.f.vote.arg
  have live := bidLive act yes
  obtain ⟨active,alive,bid,order⟩ := Wings.dualVote act live yes
  have matchHue := (act.live_hue active live).symm.trans hue
  have center : p.f.vote.arg.center = Wings.word (g:=g) j a.o p.p.u := by
    rw [←p.home]
    exact (Duet.Any.vote_seat p.fits p.cap p.center active.1).trans (Nineteen.raw_at j.r j.h j.gridline p.cap)
  refine ⟨after,?_,?_⟩
  · rw [←center]
    unfold signaled
    rw [Bool.not_not]
    exact ⟨active.1,active.2,bid,matchHue⟩
  intro w out
  change w.2.1.kind ≠ .vac ∧ w.2.1.kind ≠ .latent ∧ (w.2.1.req (!(!a.d))).on = true ∧
    w.2.1.core.val.color = _
  rw [out,Bool.not_not]
  exact ⟨live,alive.2,order,hue⟩

end Slot

end
end Gacs.Paper.Frontier.Cradle.Glass.Soundings
