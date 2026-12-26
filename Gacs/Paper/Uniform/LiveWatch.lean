module

public import Gacs.Paper.Uniform.LiveSystematic

/-! I → G. Show that the real §18 mail moves and the later Hold
vote do not overwrite the §19.1 information pins during Compute. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

/-- The exact range used below consists of Util, Retrieved, the
arguments, decoding scratch, checks, and both argument adjacency pins. -/
def watch (k : ℕ) := 2 ≤ k ∧ k ≤ 6 ∨ 16 ≤ k ∧ k ≤ 42 ∨ 133 ≤ k ∧ k ≤ 134

variable {j k : ℕ} {o : Orders}

def quiet (o : Orders) (k : ℕ) := o.move k = none ∧ o.action k = .keep

theorem quiet.act (a : quiet o k) (h : k ≠ j) (u : Act) : quiet (o.act j u) k :=
  ⟨a.1, by rw [Orders.act]; dsimp; rw [ite_eq_right h]; exact a.2⟩

theorem quiet.take (a : quiet o k) (h : k ≠ j) (x : Ref) : quiet (o.take j x) k := by
  rcases x with ⟨_|b,n⟩
  · exact a.act h _
  exact ⟨by simp only [Orders.take,ite_eq_right h]; exact a.1,a.2⟩

theorem quiet.write (a : quiet o k) (b : watch k) (d l : Bool) (f : Field) (z : Mutation) :
    quiet (z.write d l f o) k := by
  have g : 32 ≤ track d l f ∧ track d l f ≤ 39 := by
    have hs (x : Bool) : x.toNat ≤ 1 := by cases x <;> decide
    unfold track Slot.link
    have := hs d; have := hs l; have := hs (f == .pay)
    omega
  have h (x : Bool) : k ≠ Slot.box (track d l f) x := by
    unfold Slot.box
    unfold watch at b
    cases x <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  have both (u : Option Bool) (j : ℕ) : quiet (o.pair (track d l f) u j) k :=
    (a.take (h false) (u,Slot.box j false)).take (h true) (u,Slot.box j true)
  cases z
  · exact a
  · exact (a.act (h false) _).act (h true) _
  · exact both none (if f == .pay then Slot.display d else Slot.util)
  · rename_i _ src
    exact both (some (!d)) src

theorem silent (s : Level) (r : Reading) (i : Ten.Input Card) (b : watch k) :
    quiet (send s r i {}) k := by
  have two {o : Orders} (a : quiet o k) (d l : Bool) :=
    (a.write b d l .util (edit s r i d l .util)).write b d l .pay (edit s r i d l .pay)
  have ini : quiet {} k := ⟨rfl,rfl⟩
  exact two (two (two (two ini false false) false true) true false) true true

theorem quiet.hold (a : quiet o k) (b : watch k) (s : Level) (age : ℕ) :
    quiet (Live.hold s age o) k := by
  have h (x : Bool) : k ≠ Slot.box Slot.hold x := by
    unfold watch at b
    cases x <;> simp [Slot.box,Slot.hold] <;> omega
  unfold Live.hold
  split
  · exact (a.act (h false) _).act (h true) _
  exact a

theorem watch.stored (h : watch k) : Ribbon.stored k = true := by
  unfold Ribbon.stored
  apply decide_eq_true
  unfold Slot.boxes Ribbon.count
  unfold watch at h
  omega

end
end Gacs.Paper.Uniform.Live.Systematic
