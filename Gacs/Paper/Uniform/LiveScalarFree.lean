module

public import Gacs.Paper.Uniform.LiveScalarSelect

/-! §19.11. The upper and lower Hold banks are free of both physical reverse-spread routes and subsequent display copies. The inner courier and buffered turn are checked on both legs. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Scalar
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n k j r : ℕ} {y : Wave.Triple s}

open Pulse Pulse.BusRun

variable (b : Bool)

theorem off {j : ℕ} (z : j ≠ Slot.hold) (a : Bool) :
    Place.bank (Slot.box j a) ≠ Place.bank (Slot.box Slot.hold b) := by
  intro e
  have h := Place.bank.inj e
  rw [Mail.equality] at h
  exact z h.1

theorem guarded (c : Copy) (s : Level) (t : ℕ)
    (g : c.dst.place ≠ .bank (Slot.box Slot.hold b)) :
    Proc.avoids (c.run s t) (Slot.box Slot.hold b) := by
  have ok (a : Copy) {r : Bool} (e : c.route s.Q r = some a) :
      a.dst.place ≠ .bank (Slot.box Slot.hold b) := by
    unfold Copy.route at e
    split at e
    · split at e
      · contradiction
      cases e;exact g
    dsimp only at e
    cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true,Option.some.injEq] at e
    · subst a;exact off b (by decide) _
    subst a;exact g
  rw [Copy.run]
  split
  · intro _ a;cases a
  intro k r
  obtain ⟨a,e,eq⟩ := Option.map_eq_some_iff.mp r
  subst k
  have inner : Slot.box Slot.hold b ≠ a.inner ∧ Slot.box Slot.hold b ≠ a.inner+1 := by
    unfold Copy.inner
    cases a.travel <;> cases b <;> decide
  exact ⟨inner.1,inner.2,ok a e⟩

def waits (b : Bool) (q : Task) := Does q b (fun x => x (Slot.box Slot.hold b))

theorem holdLeg (u : Option Leg) (avoid : Proc.avoids u (Slot.box Slot.hold b)) :
    waits b (Live.copy u) := by
  refine ⟨rfl,?_⟩
  intro advance s I o shown e
  let k := Slot.box Slot.hold b
  let z := (carrying s I u o advance).2
  have info : Proc.action z k = Mail.idle := (Proc.courier o s I u advance avoid).trans e
  have g := Prod.mk.inj info
  have head : sharedSlot k = true := by cases b <;> decide
  have here : Ribbon.stored k = true := by cases b <;> decide
  change weave I (Live.visible (Live.merge (mirror z) {}) shown) k = I.center.old.narrow k
  have l : z.move k = none := g.1
  have r : z.action k = .keep := g.2
  simp [weave,Live.visible,Live.merge,mirror,l,r,head,here,actBit,screen]

theorem holdIdle : waits b blank := holdLeg b none (by intro _ h;cases h)

theorem holdSpread (s : Level) (i target start t : ℕ) (back : Bool) (e : target ≠ Slot.hold) :
    waits b (Live.copy (spread s i target start t back)) := by
  apply holdLeg
  unfold spread
  dsimp only
  split
  · intro _ h;cases h
  apply guarded
  cases back <;> simp only [Bool.false_eq_true,ite_false,ite_true,Copy.reverse,unload] <;> split
  · exact off b e _
  · exact off b e _
  · intro h;cases h
  exact off b (by decide) _


end
end Gacs.Paper.Uniform.Live.Parity.Scalar

