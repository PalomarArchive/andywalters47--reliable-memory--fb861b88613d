module

public import Gacs.Paper.Uniform.LiveParityNormalize

/-! §19.1. A completed normalization or weighted reduction has
no effect on the materialized old inputs, checks already returned,
or physical registers outside the code writer. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


variable {N P src z : ℕ} {x : Trace} {e : Permute} {f g : Job}

def vacant (i : ℕ) := (i < left ∨ result < i) ∧ i < Slot.boxes

theorem quiet (h : vacant k) : External k := by
  obtain ⟨a,b⟩ := h
  unfold left at a
  exact ⟨a.imp_left (fun e => by unfold carrier;omega),b⟩

theorem group_keeps (h : vacant k) (r i w n z P src : ℕ) (e : Permute) :
    (group w P n z src e r i).action k = .keep := by
  obtain ⟨a,b⟩ := h
  rw [group]
  split
  · apply cold
    · unfold result at a
      exact ⟨a.imp_right (fun e => by unfold sum;omega),b⟩
    have h := register w n z (e (i/w/P) (i/w%P)) src (r/cost w)
    unfold left result at a
    unfold numerator contribution at h
    omega
  rfl

theorem sweep_keeps (h : External k) (N src : ℕ) (dir : Bool) (a : Choice) (r i : ℕ) :
    (sweep N src dir a r i).action k = .keep := by
  have e := h.1
  unfold carrier result at e
  unfold sweep
  dsimp only
  split_ifs <;> apply other <;> simp only [carrier,transit,shadow,result] <;> omega

theorem reduce_keeps (h : vacant k) (r i w n z P N src : ℕ) (e : Permute) :
    (reduce N w P n z src e r i).action k = .keep := by
  rw [reduce]
  split
  · exact group_keeps h _ _ _ _ _ _ _ _
  exact sweep_keeps (quiet h) _ _ _ _ _ _

def thenJob (n : ℕ) (f g : Job) : Job :=
  fun z i => if z < n then f z i else g (z-n) i

theorem split_run (p : Plays N x t (n+v) (thenJob n f g)) :
    Plays N x t n f ∧ Plays N x (t+n) v g := by
  constructor
  · intro r h i e k z
    have a := p r (by omega) i e k z
    rwa [thenJob,ite_eq_left h] at a
  apply p.block le_rfl
  intro r _
  funext i
  rw [thenJob,ite_eq_right (by omega),Nat.add_sub_cancel_left]

def place (src dst : ℕ) : Job := fun _ _ => write dst (.copy (none,src))

theorem placed (p : Plays N x t 1 (place src k)) (e : i < N) (h : k < Slot.boxes) :
    x (t+1) i k = x t i src := by
  have q := p 0 (by decide) i e k h
  rw [place,written] at q; exact q


end
end Gacs.Paper.Uniform.Live.Parity

