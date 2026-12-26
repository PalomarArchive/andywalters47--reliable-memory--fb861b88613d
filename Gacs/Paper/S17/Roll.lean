module

public import Gacs.Paper.S17.Rung

/-! Lemma 17.2(1) → §20.2. Recover an actual full Purge
window on every older detached letter by charging the
individual observations in quarter lower periods. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene atCell)
variable {s : Level} {S D : Type} {A : Scene s S D} {I : Set ℤ} {x : ℤ}
    {a T t u v : Time} {f : Gap15.Fields A} {n m : ℕ}

/-- A larger allowance only weakens the age condition. -/
theorem durable.more {z : Cell s} (d : durable z n) (l : n ≤ m) : durable z m :=
  d.imp_right (fun e => e.trans (Nat.add_le_add_left l _))

namespace Scan
variable (b : Scan f I a T)
include b

/-- Recover the earlier letter itself, with the same present
colony index. Each physical switch used backwards reduces the
remaining time allowance by at least one unit. -/
theorem roll (h : a+46*A.M.P.upper ≤ u) (k : u ≤ t) (d : t ≤ T)
    (o : Detached A I a ⟨x,t⟩) (y : durable (atCell A ⟨x,t⟩) n)
    (e : n+m ≤ 40000) (q : t ≤ u+(m:Time)*(A.M.P.lower/4)) :
    Detached A I a ⟨x,u⟩ ∧
    index (atCell A ⟨x,u⟩).toHead = index (atCell A ⟨x,t⟩).toHead ∧
    durable (atCell A ⟨x,u⟩) (n+m) := by
  induction m generalizing n t with
  | zero =>
    have p : u = t := k.antisymm (by simpa using q)
    subst t
    exact ⟨o,rfl,y⟩
  | succ m ih =>
    by_cases sw : ∃ i, u < i ∧ i ≤ t ∧ switch A.h x i
    case neg =>
      have eq : ∀ i, u ≤ i → i ≤ t → atCell A ⟨x,i⟩ = atCell A ⟨x,t⟩ := by
        intro i l p
        have g : A.h x t = A.h x i := by
          by_contra miss
          obtain ⟨j,k₀,e₀,s₀⟩ := change_between b.ground.regular.right p miss
          exact sw ⟨j,l.trans_lt k₀,e₀,s₀⟩
        unfold atCell; simp only [g]
      have run : Upright A x u t := ⟨b.ground,fun i l p =>
        by rw [eq i l p]; exact o.live,fun i l p =>
        (b.survey _ o.here i (le_self_add.trans (h.trans l)) (p.trans d)).2⟩
      refine ⟨o.back (le_self_add.trans h) (run.live _ le_rfl k) (run.path k),?_⟩
      rw [eq _ le_rfl k]
      exact ⟨rfl,y.more (by omega)⟩
    obtain ⟨v,z,r⟩ := b.rung o (le_self_add.trans h) k d sw
    obtain ⟨j,c,p⟩ := b.preceding o h d r (by omega) y
    rcases le_or_gt u v with l|l
    · rw [max_eq_right l] at j c p
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at q
      have lim := le_of_add_le_add_right ((r.shot.trans r.stop).trans q)
      obtain ⟨w,eq,z₀⟩ := ih l ((r.before.le.trans r.stop).trans d) j p (by omega) lim
      exact ⟨w,eq.trans c,z₀.more (by omega)⟩
    rw [max_eq_left l.le] at j c p
    exact ⟨j,c,p.more (by omega)⟩

end Scan

end
end Gacs.Paper.Seventeen
