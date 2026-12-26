module

public import Gacs.Paper.Frontier.Channel
public import Gacs.Paper.Control.Clocks

/-! Index all physical statements by one actual started path and lower reliability. The full reached alphabet carries the same local rule at every level. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

/-- The universal domain of a local proof. All data here
are supplied by the antecedent of Physical.play or LocalTransport,
including the same sampled history and its one level of checks. -/
structure Stage (p : Design) (d : ℝ) where
  trial : Trial p.base d
  n : ℕ
  w : Sample p.base
  start : w ∈ SelfOrg.starts trial
  ok : reliable p.orbit trial n w

open Fifteen
namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

abbrev s := p.lev j.n
abbrev L := p.floor j.n
abbrev U := p.floor (j.n+1)
abbrev r := p.reader j.n
abbrev c := p.flags j.n
abbrev h := p.history j.n j.w
abbrev M := p.M j.trial j.n
abbrev A := Twenty.scene j.r j.h j.c j.M
abbrev cell := p.cell j.n
abbrev take := p.take j.n

def fields : Gap15.Fields j.A where
  repair v := (j.cell v).2.repair
  delay v := (j.cell v).2.markWait
  death v := (j.cell v).2.slow
  actor _ := rfl

/-- All later uses of Ground have constructive clock and
letter projections for this very stage. -/
theorem ground : Ground j.A where
  regular := j.ok.1.1
  tests := j.ok.2
  fitting _ _ h := p.fits_ink j.n h
  letters v l := ⟨(p.present j.n v).mpr l.1,fun z => l.2 ((p.latent_iff j.n v).mp z)⟩

theorem physical (w : Config ℤ j.L.S) (x : ℤ) (v : j.L.S)
    (h : Ten.produced j.M.L j.M.Tr (Ten.neighborhood j.M.L j.M.B w x) v) :
    Control.Follows (j.take (Fourteen.ports j.M.L (Ten.neighborhood j.M.L j.M.B w x)))
      (j.cell v).2 :=
  p.follow j.n w x v h

theorem normalize (i : Ten.Input j.L.S) (v : j.L.S)
    (h : Ten.produced j.M.L j.M.Tr i v) :
    ∃ k : Ten.Input j.L.S, k.center = i.center ∧ k.side = i.side ∧
      (∀ b, i.adjacent b = true → (j.cell i.center).2.core.val.color = (j.cell (i.side b)).2.core.val.color →
        k.adjacent b = true) ∧
      (Gap15.Fields.physical (A := j.A) i → k = i) ∧
      Control.Follows (j.take (Fourteen.ports j.M.L k)) (j.cell v).2 := by
  by_cases g : Gap15.Fields.physical (A := j.A) i
  · obtain ⟨w,x,rfl⟩ := g
    exact ⟨_,rfl,rfl,fun _ a _ => a,fun _ => rfl,j.physical w x v h⟩
  obtain ⟨k,l,e,b,_,k₀⟩ := p.legal_write j.n i v h
  exact ⟨k,l,e,b,fun y => (g y).elim,k₀⟩

/-- A legal pair of letters has a compatible control
neighborhood even when the original input was unphysical. -/
theorem allowed {x y : j.L.S} (a : Ten.allowed j.M.L j.M.Tr x y) :
    ∃ i : Ten.Input (Control.S j.s), i.center = j.cell x ∧ Control.Follows i (j.cell y).2 := by
  obtain ⟨i,rfl,g⟩ := a
  obtain ⟨k,h,_,_,_,c⟩ := j.normalize _ _ g
  exact ⟨_,congrArg j.cell h,c⟩

section Flank
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- A wide guard centered at most one body away. It still covers the reach of every
colony at most one body from `x`. -/
def flanked (x : ℤ) (a : Time) : Prop :=
  ∃ c, |x-c| ≤ (j.s.next.B:ℤ) ∧ Twenty.guarded j.r j.h c a true

variable {j} in
theorem flanked.of {x : ℤ} {a : Time} (wide : Twenty.guarded j.r j.h x a true) : j.flanked x a :=
  ⟨x,by simp,wide⟩

variable {j} in
/-- The region of a flanked guard which does not depend on its center. -/
theorem flanked.clear {x z : ℤ} {a t : Time} (wide : j.flanked x a) (act : Ten.active j.s.next.high a t)
    (lo : 10*x-21*(j.s.next.B:ℤ) ≤ 10*z) (hi : 10*z < 10*x+31*(j.s.next.B:ℤ)) :
    decoded j.r j.h z t ∉ j.U.L.bad := by
  obtain ⟨c,near,held⟩ := wide
  intro bad
  refine held t act ⟨z,?_,bad⟩
  change z ∈ Ten.I j.s.next.B c true
  rw [Ten.in_I]
  rw [abs_le] at near
  simp only [ite_true]
  omega

variable {j} in
theorem flanked.side {x o : ℤ} {a : Time} (wide : j.flanked x a) (near : |o-x| ≤ (j.s.next.B:ℤ)) :
    Twenty.guarded j.r j.h o a false := by
  rintro t act ⟨z,inside,bad⟩
  change z ∈ Ten.I j.s.next.B o false at inside
  rw [Ten.in_I] at inside
  rw [abs_le] at near
  simp only [Bool.false_eq_true,ite_false] at inside
  exact wide.clear act (by omega) (by omega) bad

end Flank

end Stage

end
end Gacs.Paper.Frontier
