module

public import Gacs.Paper.Uniform.LiveParityGuard

/-! §19.1. Within each contiguous w-column arithmetic
word a broadcast walks outwards. A receiving column has a
strictly nearer donor, untouched throughout the same pulse. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}

namespace Pulse
variable {N z src dst home : ℕ} {f : ℕ → Orders}

theorem window {g : ℕ → Orders} (fit : j+w ≤ N)
    (agree : ∀ a < w, f (j+a) = g a) (o : safe w g) (b : i < w) :
    valid N (j+i) f := by
  unfold valid
  rw [agree i b]
  obtain ⟨h,u⟩ := o i b
  refine ⟨h,fun k y => ⟨(u k y).1,lift (u k y).2 ?_⟩⟩
  rintro r ⟨a,v,e,p⟩
  have eq : cell (j+i) r = j+cell i r := by
    obtain ⟨q,l⟩ := r
    cases q with
    | none => rfl
    | some d => cases d <;> simp only [cell] at * <;> grind
  refine ⟨a,fun q => by have := v q;omega,by omega,?_⟩
  rw [eq,agree _ e,p]

theorem broadcast (v : home < w) (h : own dst) (u : own src) (y : src ≠ dst) :
    safe w (flood src dst home z) := by
  intro i b
  apply set (dst:=dst) (a:=send src dst home z i) rfl h
  unfold send
  split
  · exact ⟨u,by simp,b,other _ y⟩
  next e =>
    split
    next r =>
      refine ⟨h,by simp,show i+1<w by omega,?_⟩
      change (write dst (send src dst home z (i+1))).action dst = _
      rw [written]
      unfold send
      split_ifs <;> first | rfl | omega
    split
    next l =>
      refine ⟨h,fun _ => by omega,show i-1<w by omega,?_⟩
      change (write dst (send src dst home z (i-1))).action dst = _
      rw [written]
      unfold send
      split_ifs <;> first | rfl | omega
    trivial

theorem couple {a b : ℕ} (x : a < w) (y : b < w) :
    safe w (pair w a b z) := by
  unfold pair
  by_cases t : z < w
  · simp only [ite_eq_left t]
    exact broadcast x (by unfold own tmpL;omega) (by unfold own left;omega) (by decide)
  by_cases s : z < 2*w
  · simp only [ite_eq_right t,ite_eq_left s]
    exact broadcast y (by unfold own tmpR;omega) (by unfold own right;omega) (by decide)
  simp only [ite_eq_right t,ite_eq_right s]
  intro i q
  by_cases e : z = 2*w
  · apply solo (dst:=term) (a:=mask w a b i) q (by simp [e]) (by unfold own term;omega)
    unfold mask;split
    · simp only [inputs,fresh,tmpL,tmpR,term,own];simp
    trivial
  by_cases r : z = 2*w+1
  · apply solo (dst:=sum) (a:=.xor (none,acc) (none,term)) q (by simp [r])
      (by unfold own sum;omega)
    simp only [inputs,fresh,acc,term,sum,own];simp
  apply copy (dst:=acc) (src:=sum) q (by simp [e,r])
    (by unfold acc own;omega) (by unfold sum own;omega) (by decide)

theorem field (h : 0 < w) (b : z < productCost w) :
    safe w (product w z) := by
  unfold product
  by_cases e : z = 0
  · simp only [ite_eq_left e]
    exact fun _ a => solo (dst:=acc) (a:=.fill false) a rfl (by unfold own acc;omega) trivial
  simp only [ite_eq_right e]
  have a : (z-1)/ticks w < w*w := (Nat.div_lt_iff_lt_mul (by unfold ticks;omega)).mpr
    (by unfold productCost at b;omega)
  exact couple ((Nat.div_lt_iff_lt_mul h).mpr a) (Nat.mod_lt _ h)


end Pulse

end
end Gacs.Paper.Uniform.Live.Parity

