module

public import Gacs.Paper.Frontier.Ignition
public import Gacs.Paper.Time19.Visibility
public import Gacs.Paper.Lift21.Retained

/-! §21.11. The stopped choices, live visits, and growth of those
very visits all use one strategy on the installed machine. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Lift21
open scoped Classical Control
noncomputable section

structure Paid (strategy : Ignition.Choice) : Prop where
  nonzero : ∀ g (m : Trial (Assembly.receiver.design g).base g.val) (n : ℕ) (x : ℤ), 1 ≤ (strategy g m n x).limit
  boundTime : ∀ g (m : Trial (Assembly.receiver.design g).base g.val) (n : ℕ) (x : ℤ),
    let p := Assembly.receiver.design g
    let y := strategy g m n x
    ∀ w ∈ Lift21.pending m p.orbit n x, ∀ i r, y.ask w i = some r →
      1 ≤ Lift21.anchorTime r ∧ Lift21.anchorTime r + 3*upper p.plan.R n ≤ y.limit
  inside : ∀ g (m : Trial (Assembly.receiver.design g).base g.val) (n : ℕ) (x : ℤ),
    let p := Assembly.receiver.design g
    let y := strategy g m n x
    ∀ w ∈ Lift21.pending m p.orbit n x, ∀ i r, y.ask w i = some r →
      Lift21.exposure p.plan n r ⊆ Lift21.zone p.plan n x
  localChoice : ∀ g (m : Trial (Assembly.receiver.design g).base g.val) (n : ℕ) (x : ℤ),
    let p := Assembly.receiver.design g
    let y := strategy g m n x
    ∀ w ∈ Lift21.pending m p.orbit n x, ∀ i r, y.ask w i = some r →
      ∀ v ∈ Lift21.pending m p.orbit n x,
        Lift21.agrees y.sites (Lift21.anchorTime r) w v → y.ask v i = some r
  apart : ∀ g (m : Trial (Assembly.receiver.design g).base g.val) (n : ℕ) (x : ℤ),
    let p := Assembly.receiver.design g
    let y := strategy g m n x
    ∀ w ∈ Lift21.pending m p.orbit n x, ∀ i j, i.1 ≠ j.1 → ∀ r s,
      y.ask w i = some r → y.ask w j = some s →
        Disjoint (Lift21.exposure p.plan n r) (Lift21.exposure p.plan n s)
  narrow : ∀ g (m : Trial (Assembly.receiver.design g).base g.val) (n : ℕ) (x : ℤ),
    let p := Assembly.receiver.design g
    let y := strategy g m n x
    ∀ w ∈ Lift21.pending m p.orbit n x, ∀ i j, i ≠ j → ∀ r s,
      y.ask w i = some r → y.ask w j = some s →
        Disjoint (Lift21.atSite p.plan n r.2.1 r.2.2) (Lift21.atSite p.plan n s.2.1 s.2.2)
  initial : ∀ g (m : Trial (Assembly.receiver.design g).base g.val) (n : ℕ) (x : ℤ),
    let p := Assembly.receiver.design g
    let y := strategy g m n x
    ∀ w ∈ Lift21.pending m p.orbit n x, (∃ z, Lift21.seed m p.orbit n x w z) →
      ∃ z, y.tag w 0 z ∧ z.date ≤ Lift21.openAt p.plan n 0
  real : ∀ g (m : Trial (Assembly.receiver.design g).base g.val) (n : ℕ) (x : ℤ),
    let p := Assembly.receiver.design g
    let y := strategy g m n x
    ∀ w ∈ Lift21.pending m p.orbit n x, ∀ i z, y.tag w i z →
      Lift21.live p.orbit n (p.germ n) w z

def Aim : Prop := ∃ strategy : Ignition.Choice, Paid strategy ∧ Ignition.growth strategy

/-- A seed may still be latent. Search for an actual positive germ
before charging any contest. -/
def startsNear (f : Layout) (n : ℕ) (x y : ℤ) (k : ℕ) : Prop :=
  x-78*big f n < y ∧ y < x+79*big f n ∧
    (k : Time) ≤ openAt f n 0

def First : Prop :=
  ∀ g (m : Trial (installed g).base g.val) n x,
    let p := installed g
    ∀ w ∈ Lift21.pending m p.orbit n x, (∃ z, seed m p.orbit n x w z) →
      ∃ k y, startsNear p.plan n x y k ∧ live p.orbit n (p.germ n) w ⟨y,k⟩

end
end Gacs.Paper.Frontier.Time19.Chase
