module

public import Ports.Plan

/-! CLAUDE_1, 24 December 2026. §§8.6, 18-20. **Between two votes a latch does not change.** -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
open Cradle.Glass
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
variable {e : j.Task} {q : Six.Schedule (completed e).window} {b i k m n₁ n₂ : ℕ} {s t : Time}

theorem select_early {Q step i a : ℕ} (v : Ten.Input View) (tap : FiveEcho.Tap) (raw : Memory) (h : a < step) :
    (FiveEcho.select Q step i a v tap raw).latch.receiving = true := by
  simp [FiveEcho.select,h]

/-- A column that is open, or so young that it opens by itself, is open at every later date before the next vote. -/
theorem Rule.persists (R : Rule j) (cap : captures j.r j.h e.x e.u) (row : members j.r j.h e.x e.u)
    (c : Duet.Any.Column (completed e).window q i)
    (gs : Gate (completed e).window q.pivot q.summit n₁ s) (gt : Gate (completed e).window q.pivot q.summit n₂ t) (st : s ≤ t)
    (warm : (completed e).window.u+62000000*j.s.high ≤ s) (low : 16*b*FiveEcho.spacing j.s+4184*j.s.Q ≤ n₁)
    (high : n₂+2*j.s.Q < (16*b+16)*FiveEcho.spacing j.s+4181*j.s.Q) (on : b < 32)
    (open' : n₁+2*j.s.Q < FiveEcho.spacing j.s ∨ (Post.memory j e.x i s).latch.receiving = true) (late : FiveEcho.spacing j.s+2*j.s.Q ≤ n₂) :
    (Post.memory j e.x i t).latch.receiving = true := by
  have room : 400000000 ≤ j.s.plan.R := le_trans (by decide) (Assembly.receiver.room g)
  obtain ⟨sp,big,bl,comp,_,_⟩ := slot_sizes j
  obtain ⟨_,_,cap'⟩ := spaces j on
  have z := q.above
  obtain ⟨S⟩ := z.site room cap (roomy j) (fun x => Caller.bank (Ribbon.receiver305 g).frame j.n x) st gt.hi warm
  have pin : j.pinTime (completed e).window.u Twelve.reach ≤ s := by
    rw [j.pin_cost]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans warm
  have a₁ := gs.near z room (by omega) warm c.on c.run
  have a₂ := gt.near z room (by omega) (warm.trans st) c.on c.run
  have s16 : (16*b+17)*FiveEcho.spacing j.s = (16*b+16)*FiveEcho.spacing j.s+FiveEcho.spacing j.s := Nat.succ_mul _ _
  have R' := S.own pin gt.hi c.on c.run
  refine (R'.induct (fun n x => n₁ ≤ n+2*j.s.Q ∧ (n < (16*b+16)*FiveEcho.spacing j.s+4181*j.s.Q → FiveEcho.spacing j.s ≤ n →
      x.latch.receiving = true)) s t ⟨le_rfl,st⟩ ⟨st,le_rfl⟩ st ⟨a₁.1,fun _ h => ?_⟩ ?_).2 (by omega) (by omega)
  · rcases open' with y|y
    · omega
    exact y
  rintro u v hu hv call le up ⟨l,ih⟩
  refine ⟨l.trans (Nat.add_le_add_right le _),fun h _ => ?_⟩
  have h' : heightAt j (completed e).window.y i u < (16*b+16)*FiveEcho.spacing j.s+4181*j.s.Q := le.trans_lt h
  obtain ⟨view,tap,raw,old,_,new⟩ := R.at_call S room row gt.hi warm call (by omega)
  rw [new]
  by_cases early : heightAt j (completed e).window.y i u < FiveEcho.spacing j.s
  · exact select_early view tap raw early
  push Not at early
  rw [FiveEcho.select_open view tap raw early,old]
  · exact ih h' early
  by_contra bad
  push Not at bad
  have lo := (Nat.le_div_iff_mul_le (show 0 < FiveEcho.spacing j.s by omega)).mpr (show 16*b*FiveEcho.spacing j.s ≤ heightAt j (completed e).window.y i u by omega)
  have hi := (Nat.div_lt_iff_lt_mul (show 0 < FiveEcho.spacing j.s by omega)).mpr (show heightAt j (completed e).window.y i u < (16*b+17)*FiveEcho.spacing j.s by omega)
  have dm := (Nat.div_add_mod' (heightAt j (completed e).window.y i u) (FiveEcho.spacing j.s)).symm
  obtain ⟨w,mod⟩ := bad
  have which : heightAt j (completed e).window.y i u/FiveEcho.spacing j.s = 16*b ∨ heightAt j (completed e).window.y i u/FiveEcho.spacing j.s = 16*b+16 := by omega
  rcases which with w|w <;> rw [w] at dm <;> omega

variable {P T : ℕ → Time} {L H : ℕ → ℕ → Time}

/-- **All columns are open during the samples of a group if they were after the vote before.** -/
theorem Plan.open_samples (p : Plan e q P T L H) (R : Rule j) (cap : captures j.r j.h e.x e.u) (row : members j.r j.h e.x e.u)
    (on : b < 32)
    (before : ∀ c, c+1 = b → AllOpen e q (T c)) : ∀ m < 16, AllOpen e q (H b m) := by
  intro m hm i c
  obtain ⟨sp,big,bl,comp,_,_⟩ := slot_sizes j
  obtain ⟨x1,x2,x3⟩ := spaces j on
  have s0 : slotAge j.s b m = (16*b+m+1)*FiveEcho.spacing j.s := rfl
  have up : (16*b+m+1)*FiveEcho.spacing j.s ≤ (16*b+16)*FiveEcho.spacing j.s := Nat.mul_le_mul_right _ (by omega)
  have down : (16*b+1)*FiveEcho.spacing j.s ≤ (16*b+m+1)*FiveEcho.spacing j.s := Nat.mul_le_mul_right _ (by omega)
  have one : (16*b+1)*FiveEcho.spacing j.s = 16*b*FiveEcho.spacing j.s+FiveEcho.spacing j.s := Nat.succ_mul _ _
  obtain ⟨i1,i2,i3⟩ := p.inside on hm
  have settle := p.settle on
  have PH : P b ≤ H b m := (le_self_add.trans settle).trans (i1.trans i2)
  have gt := (p.slots b on m hm).2
  rcases Nat.eq_zero_or_pos b with zero|pos
  · subst zero
    exact R.persists (b:=0) cap row c (p.pre 0 on) gt PH
      ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (p.warm on))
      (by unfold opening; omega) (by omega) on (.inl (by unfold opening; omega)) (by omega)
  obtain ⟨d,rfl⟩ : ∃ d, b = d+1 := ⟨b-1,by omega⟩
  have eq : 16*(d+1)*FiveEcho.spacing j.s = (16*d+16)*FiveEcho.spacing j.s := by ring
  have far := p.apart (Nat.lt_succ_self d) on
  have PT := (p.inside (b:=d) (by omega) hm)
  have PTd : P d ≤ T d := (le_self_add.trans (p.settle (b:=d) (by omega))).trans (PT.1.trans (PT.2.1.trans PT.2.2))
  exact R.persists (b:=d+1) cap row c (p.post d (by omega)) gt ((le_self_add.trans far.le).trans PH)
    (((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (p.warm (b:=d) (by omega))).trans PTd)
    (by unfold closing; omega) (by omega) on (.inr (before d rfl i c)) (by omega)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
