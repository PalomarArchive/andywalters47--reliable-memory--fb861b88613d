module

public import Keep24

/-! commonLatch on the joint tree, 24 Dec. **The relay for a clear task, with the date of the closed latches.**
`relay_clear` (Mail24) with `Rule.decides_at`: the kept group's sixteen samples all stand in the latches at one
date `W`. `clear_relay_at`: the same from the rule, the single cell and the arm. -/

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
variable {e : j.Task} {q : Six.Schedule (completed e).window} {b c i m n : ℕ} {d s t v₀ : Time} {k : Bool} {o : ℤ}
variable {P T : ℕ → Time} {L H : ℕ → ℕ → Time} {lost : Finset (ℕ × ℕ)}

variable {v : Bool → Time}

/-- **The relay for a clear task, with the common date of the closed latches.** -/
theorem relay_clear_at (R : Rule j) (M : MailC g j) : ∀ (e : j.Task) (init : j.startBirth),
    Twenty.guarded j.r j.h e.x e.a true → e.clearWork →
      ∃ z lo hi lost W, Deposit.Relayed e (itinerary e GTargets.relight_bound init) z lo hi lost ∧ lost.card ≤ 5 ∧
        ∀ m < 16, KeptAt (z m) e (itinerary e GTargets.relight_bound init) W := by
  intro e init wide cold
  let q := itinerary e GTargets.relight_bound init
  have cap := Twenty.captured_first j.gridline (Deposit.reads_safe init) e.openAt e.event
  have row : members j.r j.h e.x e.u := (cap.2.1 _ le_rfl le_self_add).1
  obtain ⟨P,T,L,H,p⟩ := plan q
  obtain ⟨lost,N⟩ := M e init wide cold P T L H p
  obtain ⟨vL,scL⟩ := Clear24.side_clean wide cold false
  obtain ⟨vR,scR⟩ := Clear24.side_clean wide cold true
  let v : Bool → Time := fun k => if k then vR else vL
  have sc : ∀ k, Clear24.SideClean e k (v k) := by
    intro k
    cases k
    exacts [scL,scR]
  obtain ⟨b,on,free,sound,offs,quiet,none⟩ := p.good_clear init wide cold sc cap (lost.image Prod.fst)
    (Finset.card_image_le.trans N.few)
  have free' (m) : (b,m) ∉ lost := fun bad => free (Finset.mem_image.mpr ⟨(b,m),bad,rfl⟩)
  -- the good group closes the latches, unless they were closed before
  have shut := R.accepts on cap row (p.slots b on) ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (p.warm on))
    (p.settle on) (p.post b on) (Clear24.no_risk cold _ _)
    fun i hi open' => N.equal_clear p init wide cold sc offs on quiet none sound free' hi open'
  have closed : ∃ c, ¬AllOpen e q (T c) := by
    refine ⟨b,fun all => ?_⟩
    obtain ⟨i,c⟩ : ∃ i, Duet.Any.Column (completed e).window q i := by
      rcases Duet.Any.two_columns q cap with h|h|h
      exacts [⟨_,h.1⟩,⟨_,h.1⟩,⟨_,h.1⟩]
    exact Bool.false_ne_true ((shut i c.on).symm.trans (all i c))
  -- the first group that closes them is kept
  let f := Nat.find closed
  have least : f ≤ b := Nat.find_min' closed (fun all => by
    obtain ⟨i,c⟩ : ∃ i, Duet.Any.Column (completed e).window q i := by
      rcases Duet.Any.two_columns q cap with h|h|h
      exacts [⟨_,h.1⟩,⟨_,h.1⟩,⟨_,h.1⟩]
    exact Bool.false_ne_true ((shut i c.on).symm.trans (all i c)))
  have fon : f < 32 := by omega
  have opens := p.open_samples R cap row fon fun c eq => not_not.mp (Nat.find_min closed (show c < f by omega))
  have kept := (R.decides_at fon cap row (p.slots f fon) ((p.warm fon).trans (p.order fon).1) (p.post f fon) (opens 0 (by omega))).resolve_left
    (Nat.find_spec closed)
  obtain ⟨cal,first,apart⟩ := (p.slots f fon).calendar fon init wide
  have five : ((Finset.range 16).filter fun m => (f,m) ∈ lost).card ≤ 5 := by
    refine (Finset.card_le_card_of_injOn (fun m => (f,m)) (fun m hm => (Finset.mem_filter.mp hm).2) fun a _ b _ eq => ?_).trans N.few
    exact (Prod.mk.inj eq).2
  refine ⟨reading e (H f),L f,H f,(Finset.range 16).filter fun m => (f,m) ∈ lost,
    T f,⟨five.trans (by decide),cal,first,apart,fun m hm _ _ => (kept m hm).kept,?_,?_⟩,five,kept⟩
  · intro m hm use still k o side ready i c
    exact N.served f fon m hm (fun bad => use (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm,bad⟩)) still i c.on (.inl c)
      (opens m hm i c) k o side ready
  intro m hm use still k silent i c
  exact (N.blank f fon m hm (fun bad => use (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm,bad⟩)) still i c.on (.inl c)
    (opens m hm i c) k silent).1

theorem clear_relay_at (R : Rule j) (S : Single j) (F : FilledC g j) (e : j.Task) (init : j.startBirth)
    (wide : Twenty.guarded j.r j.h e.x e.a true) (cold : e.clearWork) :
    ∃ z lo hi lost W, Deposit.Relayed e (itinerary e GTargets.relight_bound init) z lo hi lost ∧ lost.card ≤ 5 ∧
      ∀ m < 16, KeptAt (z m) e (itinerary e GTargets.relight_bound init) W :=
  relay_clear_at R (mail_clear R S F) e init wide cold

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.relay_clear_at
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.clear_relay_at
