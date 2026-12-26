module

public import Gacs.Paper.Uniform.LiveLegQuiet
public import Gacs.Paper.Uniform.LiveMailBanks

@[expose] public section

/- The projection of LiveScalarFree on the local movement, without its
auxiliary synchronized timeline. -/
namespace Gacs.Paper.Uniform.Live.TailRails
open Twelve Systematic
open scoped Classical
noncomputable section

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

theorem spreadSafe (s : Level) (i target start t : ℕ) (back : Bool) (e : target ≠ Slot.hold) :
    Proc.avoids (spread s i target start t back) (Slot.box Slot.hold b) := by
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
end Gacs.Paper.Uniform.Live.TailRails
