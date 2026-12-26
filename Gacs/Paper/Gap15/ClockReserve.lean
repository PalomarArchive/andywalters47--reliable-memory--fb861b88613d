module

public import Gacs.Paper.Gap15.ClockRefugeCost

/-! G · §16.4 → §20.2. Charge one unit of ordinary age per quarter-dwell and per discarded outer column. The cone itself supplies the clock slack needed at every intermediate read, including the very first endangered call. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}


open Fifteen Gap15

variable {j} {i : ℕ}

theorem reserve_cone (f : funded j.s) (z : inside j.s i (m+n))
    (warm : a+2*j.M.P.upper ≤ b)
    (seed : ∀ w ∈ Set.Icc a b, members j.r j.h o w ∧
      ∀ k, around i (m+n) k → (stateRow j.r j.h o w k).age.val+(m+n) < j.s.U-1)
    (clean : j.cleanStrip o i (m+n) a t)
    (bt : b ≤ t) (cost : t ≤ b+n*(j.M.P.lower/4)) :
    ∀ w ∈ Set.Icc a t, j.Strip o i m w ∧
      ∀ k, around i m k → (stateRow j.r j.h o w k).age.val+m < j.s.U-1 := by
  induction n generalizing m t with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at cost
    have eq := bt.antisymm cost
    subst t
    exact fun w h => ⟨whole_strip z (seed _ h).1,(seed _ h).2⟩
  | succ n ih =>
    rw [show m+n.succ=m+1+n by omega] at clean z seed
    let r := b+n*(j.M.P.lower/4)
    rcases le_or_gt t r with tr|tr
    · have narrow := ih z seed clean bt tr
      refine fun w h => ⟨(narrow _ h).1.shrink (Nat.le_succ _),?_⟩
      intro k l
      have g := (narrow _ h).2 k (l.weaken (Nat.le_succ _))
      omega
    have br : b ≤ r := le_self_add
    have old := ih z seed (clean.sub le_rfl le_rfl tr.le) br le_rfl
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at cost
    have wide := strip_expand_bound (cap:=j.s.U-2-m) f
      (z.smaller (Nat.le_add_right _ _)) (warm.trans br)
      (fun w h => (old w h).1) (by
        intro k l w h
        have g := (old _ h).2 k (l.weaken (Nat.le_succ _))
        omega) (clean.sub (Nat.le_add_right _ _) le_rfl le_rfl) tr cost
    refine fun w h => ⟨(wide w h).1,?_⟩
    intro k l
    have high := ((wide w h).2 k l).2
    have prior := (seed _ (show b ∈ Set.Icc a b from ⟨le_self_add.trans warm,le_rfl⟩)).2 k
      (l.weaken (by omega))
    omega


end Stage

end
end Gacs.Paper.Frontier
