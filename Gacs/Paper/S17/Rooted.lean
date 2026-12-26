module

public import Gacs.Paper.S17.RimRoot

/-! 17.2 → Crossing.steady. The donor of a still-living grant cannot disappear before the grantee. Follow the loaded links to a real untouched shoulder. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {Y : Set ℤ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q n : ℕ} {w : Purging A}

/-- The induction concerns the donor of any presently held member grant.
No continuation of that grant past its observation is requested. -/
def rootedThrough (f : Gap15.Fields A) (Y : Set ℤ) (a t : Time) (n : ℕ) :=
  ∀ x ∈ Y, ∀ j u v b, a < v → b ≤ t → Restored A x j u v b →
    loadAt f ⟨x,b⟩ < n → MemberRun A (near A x j) u b ∧ RimRoot A Y a b j (near A x j)

namespace RepairInterval
variable (r : RepairInterval A Y a t)
    (p : Protocol f) (c : ClearClock f q) (cost : t < a+(q:Time)*A.M.P.lower)
include r p c cost

/-- If the donor continues, its original supplier must be on its rear
side, and remains there at the test date by the lower-load hypothesis.
The original child site was still vacant of members at the donor read. -/
theorem ancestry (x₀ : x ∈ Y) (m : Restored A x j u v b) (l : a < v)
    (e : b ≤ t) (small : loadAt f ⟨x,b⟩ ≤ n) (ind : rootedThrough f Y a t n)
    {i : Time} (ui : u ≤ i) (k : i ≤ t) (ai : a ≤ i)
    (held : MemberRun A (near A x j) u i) : RimRoot A Y a i j (near A x j) := by
  have y₀ := r.payer _ x₀ j _ _ _ l e m
  by_cases old : member A (near A x j) a
  · exact .old y₀ old (held.live _ ⟨ui,le_rfl⟩)
  have au : a ≤ u := le_of_not_ge (fun ua => old (held.live _ ⟨ua,ai⟩))
  obtain ⟨h,w,z,aw,g⟩ := restoration r.ground p.table (r.tests _ y₀) (r.youngAt _ y₀)
    (ui.trans k) (held.live _ ⟨le_rfl,ui⟩) ⟨a,⟨le_rfl,au⟩,old⟩
  rw [r.number x₀ m l e p c cost] at small
  have depth : loadAt f ⟨near A x j,i⟩ < n := by
    rw [r.number y₀ (g.more held) aw k p c cost,←r.number y₀ g aw (ui.trans k) p c cost]
    exact small
  obtain ⟨alive,root⟩ := ind _ y₀ z _ _ _ aw k (g.more held) depth
  have dir : z = j := by
    by_contra nz
    have alt : z = !j := by cases z <;> cases j <;> first | rfl | exact (nz rfl).elim
    have pos : near A (near A x j) z = x := by rw [alt]; exact Gap15.back_site A x j
    have here := alive.live u ⟨g.before.le.trans g.ordered,ui⟩
    rw [pos] at here
    unfold member at here
    rw [(m.born.issued (m.held _ ⟨le_rfl,m.ordered⟩) p.heal).1] at here
    contradiction
  subst z
  exact r.step_root p y₀ (g.more held) aw k alive root

/-- No donor can be lost before its actual child. A hypothetical first
loss is protected from the front by the living child and from the rear by
the lower-load calculation. The held read before installation is paid
from the donor's true unannounced Die clock. -/
theorem rooted (life : LifeRules A p.kill) (k : ℕ) : rootedThrough f Y a t k := by
  induction k with
  | zero => exact fun _ _ _ _ _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim
  | succ n ind =>
    intro x x₀ j u v b av bt m small
    have y₀ := r.payer _ x₀ j _ _ _ av bt m
    have first := (m.parent r.ground p (r.tests _ x₀) av (m.ordered.trans bt)).1
    have ab := av.le.trans m.ordered
    have low := Nat.le_of_lt_succ small
    have old₀ (i : Time) := r.ancestry p c cost x₀ m av bt low ind (i:=i)
    suffices live : MemberRun A (near A x j) u b from
      ⟨live,old₀ b live.first bt ab live⟩
    by_cases ua : u ≤ a
    · exact (first.until ua av.le).paste (r.initial y₀ (first.live _ ⟨ua,av.le⟩) ab bt)
    have au := le_of_not_ge ua
    have warm : ∀ i ∈ Set.Icc u b, guard A.M A.h (near A x j) i true :=
      fun _ h => (r.tests _ y₀).check (Or.inl rfl) (au.trans h.1) (h.2.trans bt)
    have off : (A.F (A.h (near A x j) u)).dying.self = false := by
      rw [←f.actor]
      exact (m.born.issued (m.held _ ⟨le_rfl,m.ordered⟩) p.heal).2.2.1.2.2.2.2.2.2.1
    refine parent_survives r.ground p life m.before m.short m.ordered
      (first.live _ ⟨le_rfl,first.first⟩) off warm
      (fun i h m₀ z zi => r.beforeLoss _ y₀ i ⟨au.trans h.1,h.2.le.trans bt⟩ m₀ z
        ⟨zi.1,zi.2.trans bt⟩) ?_
    intro i h mem
    have ui := m.before.le.trans h.1
    have parent : MemberRun A (near A x j) u i := by
      exact ⟨r.ground,ui,mem,fun y h₀ => warm _ ⟨h₀.1,h₀.2.trans h.2.le⟩⟩
    have grant : Restored A x j u v i :=
      ⟨m.before,m.short,m.started,m.born,h.1,fun _ e => m.held _ ⟨e.1,e.2.trans h.2.le⟩⟩
    exact r.safe_root p x₀ grant av (h.2.le.trans bt) parent
      (old₀ i ui (h.2.le.trans bt) (au.trans ui) parent)

end RepairInterval

end
end Gacs.Paper.Seventeen
