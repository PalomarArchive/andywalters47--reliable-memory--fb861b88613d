module

public import Gacs.Paper.S17.RepairInterval

/-! 17.2 → Crossing.steady. Bound a lost entrant's donor and grandparent by the lower Healing counts at the actual reads. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {Y : Set ℤ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q n : ℕ} {w : Purging A}

/-- The local induction premise concerns only strictly smaller observed loads.
The requested final date may be later than the entrant's loss. -/
def beneath (f : Gap15.Fields A) (Y : Set ℤ) (a d : Time) (n : ℕ) :=
  ∀ y ∈ Y, ∀ u ∈ Set.Icc a d, member A y u → loadAt f ⟨y,u⟩ < n → MemberRun A y u d

namespace RepairInterval
variable (r : RepairInterval A Y a t)
    (p : Protocol f) (c : ClearClock f q) (cost : t < a+(q:Time)*A.M.P.lower)
include r p c cost

/-- A surviving lower rank keeps the actual donor in place until the deadline.
A read preceding the interval uses the flight witness and the old member instead. -/
theorem paid (x₀ : x ∈ Y) (m : Restored A x j u v b) (l : a < v)
    (e : b ≤ d) (T : d ≤ t) (small : loadAt f ⟨x,b⟩ ≤ n)
    (ind : beneath f Y a d n) : MemberRun A (near A x j) u d := by
  have y₀ := r.payer _ x₀ j _ _ _ l (e.trans T) m
  have z := (m.parent r.ground p (r.tests _ x₀) l (m.ordered.trans (e.trans T))).1
  rcases le_total a u with au|ua
  · rw [r.number x₀ m l (e.trans T) p c cost] at small
    exact ind _ y₀ u ⟨au,m.before.le.trans (m.ordered.trans e)⟩
      (z.live _ ⟨le_rfl,z.first⟩) small
  exact (z.until ua l.le).paste (r.initial y₀ (z.live _ ⟨ua,l.le⟩)
    (l.le.trans (m.ordered.trans e)) T)

/-- A second-generation donor was itself supplied from the rear.
At its own application to the child the reverse site was still latent. -/
theorem grandparent (x₀ : x ∈ Y) (m : Restored A x j u v b) (l : a < v)
    (e : b ≤ d) (T : d ≤ t) (small : loadAt f ⟨x,b⟩ ≤ n)
    (ind : beneath f Y a d n) (new : ¬member A (near A x j) a) :
    ∃ h w, a < w ∧ Restored A (near A x j) j h w u ∧
      MemberRun A (near A (near A x j) j) h d := by
  have y₀ := r.payer _ x₀ j _ _ _ l (e.trans T) m
  have Y₁ := r.paid p c cost x₀ m l e T small ind
  have au : a ≤ u := le_of_not_ge (fun ua =>
    new (Y₁.live _ ⟨ua,l.le.trans (m.ordered.trans e)⟩))
  obtain ⟨h,w,i,aw,g⟩ := restoration r.ground p.table (r.tests _ y₀) (r.youngAt _ y₀)
    (Y₁.first.trans T) (Y₁.live _ ⟨le_rfl,Y₁.first⟩) ⟨a,⟨le_rfl,au⟩,new⟩
  rw [r.number x₀ m l (e.trans T) p c cost] at small
  have Z := r.paid p c cost y₀ g aw Y₁.first T (Nat.le_of_succ_le small) ind
  have eq : i = j := by
    by_contra h₀
    have alt : i = !j := by cases i <;> cases j <;> first | rfl | exact (h₀ rfl).elim
    have pos : near A (near A x j) i = x := by rw [alt]; exact Gap15.back_site A x j
    have here := Z.live u ⟨g.before.le.trans g.ordered,Y₁.first⟩
    rw [pos] at here
    unfold member at here
    rw [(m.born.issued (m.held _ ⟨le_rfl,m.ordered⟩) p.heal).1] at here
    contradiction
  subst i
  exact ⟨h,w,aw,g,Z⟩

end RepairInterval

end
end Gacs.Paper.Seventeen
