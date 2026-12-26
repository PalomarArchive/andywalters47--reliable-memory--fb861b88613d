module

public import Gacs.Paper.S17.Falls
public import Gacs.Paper.Gap15.ClearClock

/-! Service needed for Returns.step in 17.2. The donor load
cannot increase within a member lifetime, and any received
load cannot decrease during a charged attempt under the
explicit delay. Both facts use the real physical switches. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Fields Protocol ClearClock Ingress near loadAt producedAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ}
    {u v t : Time} {f : Gap15.Fields A} {q : ℕ} {j : Bool}

/-- All switches during this same member life are tested.
The endpoints need not themselves be switches. -/
structure MemberRun (A : Scene s S D) (x : ℤ) (u t : Time) : Prop where
  ground : Ground A
  first : u ≤ t
  live : ∀ a ∈ Set.Icc u t, member A x a
  tests : ∀ a ∈ Set.Icc u t, guard A.M A.h x a true

namespace MemberRun
variable (h : MemberRun A x u t)
include h

/-- Every letter held on a tested member column is live. -/
theorem active {a : Time} (e : a ∈ Set.Icc u t) : (A.F (A.h x a)).kind.live := by
  have p : (A.F (A.h x a)).kind = .member := h.live a e
  rw [p]; trivial

/-- One such column supplies the input checks for
the two-phase control and death timers. -/
theorem run : IntervalChecks A.M A.h x u t :=
  ⟨h.ground.tests,h.ground.regular.right,h.ground.regular.finite,
    fun _ l d => (h.ground.letters _ (h.active ⟨l,d⟩)).1,fun a l d => h.tests a ⟨l,d⟩⟩

/-- A live-to-live 14.22 call can only preserve or clear the
load, even when the first timer was already due. -/
theorem falls (c : ClearClock f q) :
    loadAt f ⟨x,t⟩ ≤ loadAt f ⟨x,u⟩ := by
  by_contra h₀
  obtain ⟨b,d,l,g,p,m⟩ := firstExit h.ground.regular.right h.ground.regular.finite
    (x:=x) (a:=u) (t:=t) (P:=fun z => (f.repair z).healing.val ≤ loadAt f ⟨x,u⟩)
    h.first le_rfl h₀
  obtain ⟨a,w,y,_⟩ := prior h.ground.regular.finite (zero_le.trans_lt d) g
  have e := max_lt d y.1
  have eq := throughout h.ground.regular.right y (le_max_right u a) e
  have low := m _ (le_max_left u a) e
  have v₀ := h.active ⟨le_max_left u a,e.le.trans l⟩
  rw [eq] at low v₀
  have z := permitted h.ground.tests h.ground.regular.right h.ground.regular.finite w y
    (h.ground.letters _ v₀).1 (arm_self A.M (h.tests b ⟨d.le,l⟩))
  obtain ⟨i,i₀,v₁⟩ := prior_legal h.ground.regular.right y z
  obtain ⟨i',c₀,_,e₀⟩ := c.update i _ v₁ (by rw [f.actor,i₀]; exact v₀)
    (by rw [f.actor]; exact h.active ⟨d.le,l⟩)
  have k := congrArg Prod.fst e₀
  simp only [Gap15.clearStep,i₀] at k
  apply p
  rw [←k]
  split
  · exact Nat.zero_le _
  change (f.repair i'.center).healing.val ≤ _
  rw [c₀,i₀]; exact low

/-- On a granted member beginning at a real switch the full
timer is loaded. All subsequent calls consume a lower dwell
before a positive Healing can clear. -/
theorem grant (c : ClearClock f q) (d : Protocol f) (b : switch A.h x u)
    (p : Ingress A x v u j) (l : t < u+(q:Time)*A.M.P.lower) :
    loadAt f ⟨x,t⟩ = loadAt f ⟨near A x j,v⟩+1 := by
  have m : (atCell A ⟨x,u⟩).kind = .member := h.live _ ⟨le_rfl,h.first⟩
  have w := p.issued m d.heal
  have born := c.birth _ _ p.1 w.1 m
  have z : Gap15.Occupation A x u t :=
    ⟨h.ground,b,h.first,fun _ i => (h.ground.letters _ (h.active i)).1,
      fun _ i _ => arm_self A.M (h.tests _ ⟨i.1.le,i.2⟩)⟩
  have y := z.retention (k:=q) (fun z => (f.repair z).healing)
    (fun z => (c.wait z).val) (by rw [born]; exact le_rfl)
    (fun _ e _ k g => c.step g (h.active e) (h.active k))
  exact (congrArg Fin.val (y.resolve_right l.not_ge)).trans w.2.2.2.2

end MemberRun

end
end Gacs.Paper.Seventeen
