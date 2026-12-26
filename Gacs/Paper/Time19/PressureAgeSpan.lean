module

public import Gacs.Paper.Time19.PressurePredecessor

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g}
variable {y : ℤ} {r : Bool} {q t : Time} {k : ℕ}
theorem sameCount.trans {s : Level} {a b c : D s} (h : sameCount a b) (k : sameCount b c) :
    sameCount a c := by
  obtain ⟨early,calm,addr,size,start,stop⟩ := h
  obtain ⟨_,_,addr',size',start',stop'⟩ := k
  exact ⟨early,calm,addr.trans addr',size.trans size',start.trans start',stop.trans stop'⟩

theorem sameCount.self (seed : Seeded) (space : near (installed g).plan e.j.n e.x y)
    (endAt : q ≤ e.stop) (old : beforeSize (e.j.data y q)) :
    sameCount (e.j.data y q) (e.j.data y q) := by
  have good := strictStage seed g e y (nearGuard space) q endAt old.1
  exact ⟨old,fun h => old.2.not_ge (good.beyond h),rfl,rfl,rfl,rfl⟩

theorem ageSpan (seed : Seeded) (space : near (installed g).plan e.j.n e.x y)
    (endAt : q ≤ e.stop) (old : beforeSize (e.j.data y q)) (start : t ≤ q)
    (short : q ≤ t + k*(e.j.s.low/4)) (mature : k+2 ≤ agePhase (e.j.data y q)) :
    sameCount (e.j.data y t) (e.j.data y q) := by
  induction k generalizing q with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at short
    rw [start.antisymm short];exact sameCount.self seed space endAt old
  | succ k ih =>
    obtain ⟨u,_,lag,_,same,cost,partialEq⟩ := predecessor seed g e y space q endAt old (by omega)
    have older := le_self_add.trans lag
    rcases le_total u t with first|before
    · unfold Stage.data
      rcases partialEq t ⟨first,start⟩ with left|right
      · rw [left];exact same
      rw [right];exact sameCount.self seed space endAt old
    refine (ih (older.trans endAt) same.1 before ?_ (by omega)).trans same
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at short
    exact le_of_add_le_add_right (lag.trans short)

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
