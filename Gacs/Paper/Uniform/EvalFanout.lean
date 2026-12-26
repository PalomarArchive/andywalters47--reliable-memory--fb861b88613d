module

public import Gacs.Paper.Uniform.EvalAnswer
public import Gacs.Paper.Uniform.EvalSpread

/-! I → F. An intact Compute repetition. Connect each
served broadcast source to its own physical Cpt.Output
symbol. Connect each follower to the old visible neighbor.
Only the retained bits of this repetition matter outside
its service events. The schedule and absence of intervening
damage at these sites remain premises. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Eval
open Nine Twelve Frontier
open scoped Classical
noncomputable section

variable (z : Sample) {α : Type} [Fintype α] [Nonempty α]
  (b : Adjunct α) (f : Feeder) (s : Table.Spare) (A : ℕ)
  (r : Fin 3)

structure Pass where
  table : Display
  visit : ℕ
  screen : session z b f s A table visit
  stop : ℕ
  dates : ℕ → ℕ
  order : Monotone dates
  deadline : dates z.bottom.Q ≤ stop
  bits : ℕ → ℤ → Panel
  service : ℕ → ℤ → Option Sample
  paid : ∀ i, i < z.bottom.Q → ∀ p, member z.bottom.Q p →
    ∃ t y, dates i ≤ t ∧ t < dates (i+1) ∧ service t p = some y
  saved : ∀ t, t < stop → ∀ p, member z.bottom.Q p → service t p = none →
    ∀ l, bits (t+1) p (r,l) = bits t p (r,l)
  aligned : ∀ t, t < stop → ∀ p, member z.bottom.Q p → ∀ y, service t p = some y →
    Proper Uniform.device (Buffer α) y ∧ collect y.blur r ∧
    y.blur.s = z.bottom ∧ address y.blur = p ∧
    bits (t+1) p = (after Uniform.device f (localTracks Uniform.device b) s y).2.1 ∧
    (member z.bottom.Q (p-1) → panel Uniform.device α .left y.blur = bits t (p-1)) ∧
    (member z.bottom.Q (p+1) → panel Uniform.device α .right y.blur = bits t (p+1)) ∧
    (∀ l, p = (target z.bottom l:ℤ) →
      cpt Uniform.device (Buffer α) .center y.blur 1 = table visit p 1)

namespace Pass
variable {z b f s A r} (w : Pass z b f s A r)
  (h : Fabric.affordable A z.bottom z.slots.utility)
  (e : (price (self b f s) z A).space + 1 ≤ z.bottom.Q)
  (g : Table.clean z)
include h e g

def sweep (l : Lane) :
    Sweep z.bottom.Q w.stop (target z.bottom l) (expected (Table.output (self b f s) z).1 l)
      (fun t p => w.bits t p (r,l)) where
  puts t p := ∃ x, w.service t p = some x
  dates := w.dates
  order := w.order
  deadline := w.deadline
  source := by
    have d := (at_bit (from_space z.bottom z.slots ((self b f s).rules calls) A e)
      (Table.output (self b f s) z).1 l).1
    exact ⟨by omega,by omega⟩
  retained p j t u wait := w.saved t u p j (by
    cases c : w.service t p with
    | none => rfl
    | some y => exact False.elim (wait ⟨y,c⟩)) l
  write p j t u put := by
    obtain ⟨y,a⟩ := put
    obtain ⟨v,k,d,m,write,left,right,output⟩ := w.aligned t u p j y a
    rw [write,panel_step Uniform.device b f s y v,keep,ite_eq_left k,
      relay,m,d]
    by_cases o : p = (target z.bottom l:ℤ)
    · rw [ite_eq_left o,ite_eq_left o,bitAt,output l o,o,
        source z b f s A w.table w.visit h e g w.screen l]
      cases expected (Table.output (self b f s) z).1 l <;> rfl
    have q := (at_bit (from_space z.bottom z.slots ((self b f s).rules calls) A e)
      (Table.output (self b f s) z).1 l).1
    rw [ite_eq_right o,ite_eq_right o,inward]
    unfold member at j
    by_cases c : p < (target z.bottom l:ℤ)
    · rw [ite_eq_left c,ite_eq_left c,right ⟨by omega,by omega⟩]
    rw [ite_eq_right c,ite_eq_right c,left ⟨by omega,by omega⟩]
  paid i hi p j := by
    obtain ⟨t,y,l,r,v⟩ := w.paid i hi p j
    exact ⟨t,l,r,y,v⟩

theorem delivered (p : ℤ) (j : member z.bottom.Q p) (l : Lane) :
    w.bits w.stop p (r,l) = expected (Table.output (self b f s) z).1 l :=
  (w.sweep h e g l).all p j

end Pass
end
end Gacs.Paper.Uniform.Template.Eval
