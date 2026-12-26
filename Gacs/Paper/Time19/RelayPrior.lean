module

public import Gacs.Paper.Time19.RandLine

/-! Only the final broadcast age is needed on a stopped pitch. At the next age the relay instruction is inactive, even if that age is visited repeatedly. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Fifteen Gacs.Paper.Uniform
open Frontier.Caller Frontier.Caller.Field Stage WorkBand
open Live Live.Systematic Live.Parity Live.Caller.Last Live.Caller.Ballots
open scoped Classical Template.Eval Control
noncomputable section

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi t v : Time} {pivot i k : ℕ}

variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)
include b on

theorem finalWire (dt : t ∈ Set.Icc lo hi) (age : heightAt j o i t = endAge j.s) :
    ∃ u ∈ Set.Icc lo hi, heightAt j o i u = endAge j.s-1 ∧
      pin a j Systematic.relay (atPitch a j o t i) = wireIn a j o i u := by
  have ray := surveyed a j b.strip b.time b.late b.start b.room
  have room : firstAge j.s < endAge j.s := by
    have := (stages j.s).1;unfold endAge;omega
  have paid : j.s.compute ≤ firstAge j.s :=
    (Live.Caller.Ballots.times none (charge a j)).1
  change clockAt a j o i t = endAge j.s at age
  have rule : readRule a j o lo t i (endAge j.s-1) (clockAt a j o i t)
      (pin a j Systematic.relay) (wireIn a j o i) := by
    intro q v low high act late early
    have dq : q ∈ Set.Icc lo hi := ⟨low.le,act.before.le.trans (high.trans dt.2)⟩
    have dv : v ∈ Set.Icc lo hi := ⟨low.le.trans act.before.le,high.trans dt.2⟩
    split
    · exact writeWire a j b on dq dv act.called
        (show firstAge j.s ≤ clockAt a j o i q by omega)
        (show clockAt a j o i q < endAge j.s by omega) (.inl rfl)
    have h : clockAt a j o i q = endAge j.s := by omega
    have view := cutView a j b on dq dv act.called
    obtain ⟨aux,adv,e⟩ := view.effect
    have stop := (Live.Caller.Ballots.times none (charge a j)).2.2.2
    change endAge j.s + 1 + 1 < j.s.process at stop
    have job' := computes _ aux view.member view.addr (view.day.trans h) (by omega : endAge j.s < j.s.process)
    have w := Live.Caller.Last.call ⟨.guarded,305,aux⟩ j.s (sampleAt a j o i q) false adv
      (Live.Caller.Last.early _ _ (by have := view.day.trans h; omega)) (k:=Systematic.relay) (by decide) (by decide) Local.keep (by
        rw [job'];exact keepRelay (charge a j) i)
    change _ = (sampleAt a j o i q).center.old.narrow Systematic.relay at w
    rw [view.old] at w
    exact (e _ (by decide : Systematic.relay < Live.Ribbon.count)).trans w
  obtain ⟨q,v,edge,out⟩ := sampledAt a j ray on b.start b.room dt _ _
    (show j.s.compute ≤ endAge j.s-1 by omega) (by omega) rule
  exact ⟨q,⟨edge.below.le,edge.call.before.le.trans (edge.bound.trans dt.2)⟩,edge.old,out.symm⟩

theorem prevWire (dt : t ∈ Set.Icc lo hi)
    (base : firstAge j.s + 2*i < heightAt j o i t) (bound : heightAt j o i t ≤ endAge j.s) :
    ∃ u ∈ Set.Icc lo hi, firstAge j.s + 2*i ≤ heightAt j o i u ∧
      heightAt j o i u < endAge j.s ∧
      pin a j Systematic.relay (atPitch a j o t i) = wireIn a j o i u := by
  have paid : j.s.compute ≤ firstAge j.s :=
    (Live.Caller.Ballots.times none (charge a j)).1
  rcases bound.eq_or_lt with eq|lt
  · obtain ⟨u,when',cut,pushed⟩ := finalWire a j b on dt eq
    exact ⟨u,when',by omega,by omega,pushed⟩
  obtain ⟨q,start,before,act,day⟩ := b.previous on dt.1 dt.2 (by omega)
  have last := before.trans dt.2
  have warm := b.heated on start last (by omega)
  have next : heightAt j o i q ≤ heightAt j o i t :=
    b.strip.monotone on warm.le before dt.2
  exact ⟨q,⟨start,last⟩,by omega,next.trans_lt lt,
    writeWire a j b on ⟨start,last⟩ dt act (by omega) (next.trans_lt lt) (.inl rfl)⟩

end
end Gacs.Paper.Frontier.Time19
