module

public import Gacs.Paper.Uniform.LiveWatch

/-! G → §19.5. Reduce each physical instruction of a clean preparation
to the corresponding function on information bits. Inputs still come
from the actual local memory and the latched adjacency terminals. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

abbrev Action := Thread → Thread

def needed (k : ℕ) := watch k ∧ (k < 16 → k%2 = 0)

def transfer (a b : ℕ) : Action := fun x k => if k = b then x a else x k

def tallyInto (b : ℕ) : Action := fun x k =>
  if k = 2*b then Live.majority (x 38) (x 40) (x 42) else x k

def active (s : Level) (t : ℕ) (o : Orders) (q : Task) :=
  narrowRow (hold s t (q.assign o)) ((q.pending.map wires).getD {}) q.pending

def Does (q : Task) (f : Action) : Prop :=
  q.leg = none ∧
  ∀ (i : Ten.Input View) (s : Level) (t k : ℕ) (o : Orders) (seen : Bool → Bool),
    needed k → quiet o k →
      weave i (visible (active s t o q) seen) k = f (lines i.center) k

variable {k : ℕ} {o : Orders} (i : Ten.Input View) (shown : Bool → Bool)

private theorem keep (h : watch k) (a : quiet o k) :
    weave i (visible (merge (mirror o) {}) shown) k = lines i.center k := by
  have r : lines i.center k = i.center.old.narrow k := by rw [lines,feed,ite_eq_left h.stored]
  simp only [weave,visible,merge,mirror,a.1,a.2,ite_self,Option.filter_none]
  rw [r]
  simp [h.stored,actBit,screen]

theorem idle : Does blank id := by
  refine ⟨rfl,?_⟩
  intro i s t k o shown h a
  exact keep i shown h.1 (a.hold h.1 s t)

private theorem copyHere {a b : ℕ} (h : watch k) (q : quiet o k) :
    weave i (visible (merge (mirror o) (({} : Orders).act b (.copy (none,a)))) shown) k =
      transfer a b (lines i.center) k := by
  by_cases u : k = b
  · subst b
    simp [transfer,weave,visible,merge,mirror,Orders.act,h.stored,screen,copyShown,absent,
      actBit,atSide]
  have e := keep i shown h q
  rw [transfer,ite_eq_right u,← e]
  simp only [weave,visible,merge,Orders.act,ite_eq_right u]
  rfl

theorem bank (v : Visit) (read : Bool) (a b n : ℕ) :
    Does (v.comp read a b n) (transfer (2*a) (2*b)) := by
  refine ⟨rfl,?_⟩
  intro i s t k o shown h q
  exact copyHere i shown h.1 (q.hold h.1 s t)

theorem latch (v : Visit) (j : Bool) (n : ℕ) :
    Does (v.work (.adjacent j) true (.adjacency j) (.adjArgument j) n)
      (transfer (Ribbon.adj j) (Ribbon.arg j)) := by
  refine ⟨rfl,?_⟩
  intro i s t k o shown h q
  cases j <;> exact copyHere i shown h.1 (q.hold h.1 s t)

private theorem other {b : ℕ} (d : watch k) (q : quiet o k) (a : k ≠ b) (r : Ref) :
    weave i (visible (merge (mirror o) (({} : Orders).act b (.copy r))) shown) k =
      lines i.center k := by
  rw [← keep i shown d q]
  simp only [weave,visible,merge,Orders.act,ite_eq_right a]
  rfl

theorem later (v : Visit) (n b : ℕ) (r : Track) (scope : Scope)
    (dest : ¬ watch (2*b)) (scalar : ∀ j, scope ≠ .payload j) :
    Does (v.work scope false r (whole b) n) id := by
  refine ⟨rfl,?_⟩
  intro i s t k o shown h q
  have e : k ≠ 2*b := fun a => dest (a ▸ h.1)
  have z := other i shown h.1 (q.hold h.1 s t) e (source r)
  cases scope with
  | payload j => exact (scalar j rfl).elim
  | random =>
    let a : Need := ⟨v.s,v.addr,n,.random,false,r,whole b⟩
    let y := hold s t o
    change weave i (visible (merge (mirror y) (broadcast a)) shown) k = lines i.center k
    have low := h.1
    unfold watch at low
    have no₁ : k ≠ relay := by unfold relay Slot.work;omega
    have no₂ : k ≠ randOut := by unfold randOut drawSlot Slot.work;omega
    rw [← keep i shown h.1 (q.hold h.1 s t)]
    simp only [weave,visible,merge,broadcast,Orders.act,ite_eq_right no₁,ite_eq_right no₂]
    rfl
  | adjacent j => cases j <;> exact z
  | _ => exact z

/-- The votes and tallies of the idle quarter write only rails no pass observes. -/
theorem aside (v : Visit) (j : Bool) (n b : ℕ) (r : Track) (dest : ¬ watch (2*b)) :
    Does (v.work (.adjacent j) true r (whole b) n) id := by
  refine ⟨rfl,?_⟩
  intro i s t k o shown h q
  have e : k ≠ 2*b := fun a => dest (a ▸ h.1)
  have z := other i shown h.1 (q.hold h.1 s t) e (source r)
  cases j <;> exact z

theorem majority (b : ℕ) (u : 1 ≤ b) (v : b ≤ 3) :
    Does (tally b (Slot.check 0)) (tallyInto b) := by
  refine ⟨rfl,?_⟩
  intro i s t k o shown h q
  by_cases t₀ : k = 2*b
  · subst k
    have shared : sharedSlot (2*b) = true := by interval_cases b <;> decide
    let m := o.majority b 19 20 21
    have L : (hold s t m).move (2*b) = none := by
      unfold hold; split <;> exact q.1
    have A : (hold s t m).action (2*b) =
        .vote (none,38) (none,40) (none,42) := by
      unfold hold
      split <;> simp [m,Orders.majority,Orders.act,Slot.box,Slot.hold,
        show 2*b ≠ 8 by omega,show 2*b ≠ 9 by omega]
    change weave i (visible (merge (mirror (hold s t m)) {}) shown) (2*b) = _
    simp [weave,visible,merge,mirror,L,A,shared,h.1.stored,screen,absent,actBit,atSide,tallyInto]
  · have hi : k ≠ 2*b+1 := by have := h.2; omega
    have a : quiet (o.majority b 19 20 21) k :=
      (q.act (show k ≠ Slot.box b false by simpa [Slot.box] using t₀) _).act
        (show k ≠ Slot.box b true by simpa [Slot.box] using hi) _
    rw [tallyInto,ite_eq_right t₀]
    exact keep i shown h.1 (a.hold h.1 s t)


end
end Gacs.Paper.Uniform.Live.Systematic
