module

public import Gacs.Paper.S17.Quench

/-! 14.22 → 15.14, 16.4 and the old supports in 17.2.
Discharge arbitrary old Healing and Decaying counts in a
quiet colony with the proposed longer reset. The only port
assumption is that each positive display comes from a column
in the tested set. No initial timer values are prescribed. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene)
open Gap15 (ClearClock)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ}
    {a t b : Time} {f : Gap15.Fields A} {q : ℕ} {J : Set ℤ}

structure Quiet (f : Gap15.Fields A) (J : Set ℤ) (a t : Time) : Prop where
  run : ∀ x ∈ J, MemberRun A x a t
  calm : ∀ x ∈ J, ∀ b ∈ Set.Icc a t, ¬anyExposed (readAt f x b)
  ports : ∀ x ∈ J, ∀ b ∈ Set.Icc a t, ∀ j,
    ((readAt f x b).side j).healing.val = 0 ∨
    ∃ y ∈ J, (readAt f x b).side j = f.repair (A.h y b)

/-- Restrict a tested member life to any middle interval. -/
theorem MemberRun.slice {u v : Time} (r : MemberRun A x a t)
    (l : a ≤ u) (i : u ≤ v) (d : v ≤ t) : MemberRun A x u v :=
  ⟨r.ground,i,fun z e => r.live z ⟨l.trans e.1,e.2.trans d⟩,
    fun z e => r.tests z ⟨l.trans e.1,e.2.trans d⟩⟩

namespace Quiet
variable (r : Quiet f J a t) (c : ClearClock f q) (pos : 0 < q)

/-- A bound throughout the tested set controls the actual
higher-neighbor test. An outside zero display needs no timer. -/
theorem visible (r : Quiet f J a t) (m : x ∈ J) (h : b ∈ Set.Icc a t) {k : ℕ}
    (e : ∀ y ∈ J, (f.repair (A.h y b)).healing.val ≤ k) (j : Bool) :
    ((readAt f x b).side j).healing.val ≤ k := by
  rcases r.ports _ m _ h j with g|⟨y,w,d⟩
  · exact g.le.trans (Nat.zero_le _)
  rw [d]; exact e y w

include r c pos

/-- Each block of q+2 upper dwells reduces the largest
possible load by one. All observations are on the same strip
of actual continuously occupied member columns. -/
theorem layers (n : ℕ) (k : n ≤ healSpan) (m : x ∈ J)
    (l : a+(n:Time)*tau (q+1) A.M.P.upper ≤ b) (d : b ≤ t) :
    (f.repair (A.h x b)).healing.val ≤ healSpan-n := by
  induction n generalizing x b with
  | zero => exact Nat.le_of_lt_succ (f.repair (A.h x b)).healing.isLt
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at l
    have y := (r.run x m).slice le_self_add (le_self_add.trans l) d
    have h := below_ceiling y c (healSpan-n) pos (by omega)
      (fun u g => r.calm x m u ⟨le_self_add.trans g.1,g.2.trans d⟩)
      (fun u g side _ => r.visible m ⟨le_self_add.trans g.1,g.2.trans d⟩
        (fun _ h => ih (by omega) h g.1 (g.2.trans d)) side) l
    omega

/-- Forty-three blocks clear all old loads. Two further
upper dwells give a fresh Decaying read with both observed
loads zero. This theorem also covers the immediate reset
clock at q = 1. -/
theorem cleared (m : x ∈ J)
    (l : a+43*tau (q+1) A.M.P.upper+2*A.M.P.upper ≤ t) :
    (f.repair (A.h x t)).healing.val = 0 ∧ (f.repair (A.h x t)).decaying = false := by
  have when₀ : (healSpan:Time) = 43 := by norm_num [healSpan,delta]
  rw [←when₀] at l
  have z := r.layers c pos healSpan le_rfl m (le_self_add.trans l) le_rfl
  obtain ⟨i,e,w,g,p⟩ := (r.run _ m).latest ((add_le_add_left le_self_add _).trans l)
  have age := le_of_add_le_add_right (l.trans g.le)
  have quiet := r.calm _ m _ ⟨e,w.le⟩
  have low : ¬Fourteen.higher (readAt f x i) := by
    rintro ⟨j,_,k⟩
    have y := r.visible m ⟨e,w.le⟩ (fun _ h => r.layers c pos healSpan le_rfl h age w.le) j
    rw [Nat.sub_self] at y
    exact k.not_ge (y.trans (Nat.zero_le _))
  obtain ⟨_,_,real,k⟩ := c.update _ _ p (by
    change (f.repair (A.h x i)).kind.live
    rw [f.actor]; exact (r.run _ m).active ⟨e,w.le⟩)
    (by rw [f.actor]; exact (r.run _ m).active ⟨(r.run _ m).first,le_rfl⟩)
  rw [real ⟨atTime A.h i,x,rfl⟩] at k
  have out := congrArg (fun w => w.2.1) k
  change (Gap15.repairControl (readAt f x i) (f.delay (A.h x i))).2.1 =
    (f.repair (A.h x t)).decaying at out
  rw [Gap15.clear_mark _ _ quiet low] at out
  exact ⟨by omega,out.symm⟩
end Quiet

end
end Gacs.Paper.Seventeen
