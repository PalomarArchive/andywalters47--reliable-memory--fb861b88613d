module

public import Gacs.Paper.Uniform.LiveParityLocked

/-! §19.1. Every job in each check's arithmetic table
only reads registers outside its own destination. This holds
for all old bit patterns and all permitted field widths. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}

namespace Pulse
variable {N z src dst home : ℕ} {f : ℕ → Orders}

theorem terms (w n z i t j : ℕ) :
    inputs (fresh left) ((weightOps w n z i held t).a j) ∧
      inputs (fresh right) ((weightOps w n z i held t).b j) := by
  unfold weightOps coeffOps reciprocalOps raw
  split_ifs <;> simp [constant,fromSlot,inputs,fresh,own,inverse,denominator,numerator,
    left,right,weighted,held]

theorem list (h : 0 < w) (z i t : ℕ) :
    safe w (jobs w (weightOps w n z i held) t) := by
  unfold jobs invoke
  by_cases a : t%cost w = 0
  · simp only [ite_eq_left a]
    intro j e
    exact solo (a:=(weightOps w n z i held (t/cost w)).a j) (dst:=left)
      e rfl (by unfold own left;omega) (terms _ _ _ _ _ _).1
  by_cases b : t%cost w = 1
  · simp only [ite_eq_right a,ite_eq_left b]
    intro j e
    exact solo (a:=(weightOps w n z i held (t/cost w)).b j) (dst:=right)
      e rfl (by unfold own right;omega) (terms _ _ _ _ _ _).2
  by_cases c : t%cost w < productCost w + 2
  · simp only [ite_eq_right a,ite_eq_right b,ite_eq_left c]
    exact field h (by omega)
  simp only [ite_eq_right a,ite_eq_right b,ite_eq_right c]
  have g := register w n z i held (t/cost w)
  unfold numerator contribution at g
  intro j e
  exact copy (dst:=(weightOps w n z i held (t/cost w)).dest) (src:=acc)
    e rfl (by unfold own;omega) (by unfold own acc;omega) (by unfold acc;omega)

theorem grouped {P : ℕ} (h : 0 < w) (p : 0 < P)
    (room : (n+8)*(P*w) ≤ N) (e : Permute) (t : ℕ) :
    safe N (group w P n z held e t) := by
  intro i _
  by_cases a : i/w/P < n+8
  · let g := i/w/P
    let j := i/w%P
    have l : j < P := Nat.mod_lt _ p
    have eq : j*w+g*(P*w)+i%w = i := by
      calc
        _ = (j+P*g)*w+i%w := by ring
        _ = i := by rw [show j+P*g = i/w from Nat.mod_add_div _ _,Nat.mul_comm,Nat.div_add_mod]
    rw [← eq]
    exact window (blocks_fit a l w room) (fun y b => group_at h b l a t held z e)
      (list h _ _ _) (Nat.mod_lt _ h)
  exact quiet (by simp only [group,ite_eq_right a])


end Pulse

end
end Gacs.Paper.Uniform.Live.Parity

