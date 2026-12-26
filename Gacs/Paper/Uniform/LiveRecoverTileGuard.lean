module

public import Gacs.Paper.Uniform.LiveRecoverTestGuard

/-! §§13.3,19.1. The complete validator uses its six live stack slots without any old-source overlap. The checker has a fixed instruction count independent of the height. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Test
open Gacs.Strong (Word)
open Twelve Parity
variable {H s i j t a n u m b k r l : ℕ} {x : Parity.Trace}
set_option synthInstance.maxSize 1024

open Parity.Pulse
variable {M z : ℕ} {q : Level} {g : Gate} {op : Tile}

def Tile.dst : Tile → ℕ
  | .test k _ _ _ | .op k _ => k

theorem Gate.limits (h : op ∈ g.emit k) : k ≤ op.dst ∧ op.dst < k+g.highest := by
  induction g generalizing k with
  | top | upper =>
    rw [Gate.emit,List.mem_singleton] at h
    subst op
    exact ⟨le_rfl,Nat.lt_succ_self _⟩
  | invert a ih =>
    rw [Gate.emit,List.mem_append,List.mem_singleton] at h
    rw [Gate.highest]
    rcases h with h|rfl
    · exact ih h
    exact ⟨le_rfl,by have := a.base;change k < k+_;omega⟩
  | fork flag u v a b =>
    rw [Gate.emit,List.mem_append,List.mem_append,List.mem_singleton] at h
    rw [Gate.highest]
    rcases h with (h|h)|rfl
    · have := b h;omega
    · have := a h;omega
    exact ⟨le_rfl,by change k < k+_;omega⟩

theorem logicGuard (h : 112 ≤ k) (l : k+1 < 128) (f : Small) :
    Pulse.safe M (logic k f z) := by
  intro i e
  unfold logic
  cases f <;> split_ifs <;> apply Pulse.solo e rfl <;>
    simp [Small.act,inputs,fresh,own,save,ceiling] <;> omega

theorem tileGuard (h : 112 ≤ op.dst) (l : op.dst+1 < 128) (room : H ≤ M) :
    Pulse.safe M (issue H op z) := by
  cases op with
  | op k f => exact logicGuard h l f
  | test k s n b => exact checkGuard room h (Nat.lt_of_succ_lt l)

theorem measuredGuard (h : op ∈ quiz q H) : 112 ≤ op.dst ∧ op.dst+1 < 128 := by
  rw [quiz,List.mem_append,List.mem_append] at h
  rcases h with (h|h)|h
  · have u := Gate.limits h
    rw [depth] at u;omega
  · have u := Gate.limits h
    rw [show vacant.highest = 1 by rfl] at u;omega
  have u := Gate.limits h
  rw [show (noDraw H).highest = 1 by rfl] at u;omega

theorem stageGuard (room : H ≤ M) (z : ℕ) : Pulse.safe M (stage q H z) := by
  rw [stage,Album.play,stagesOf]
  cases h : (quiz q H)[z / duration H]? with
  | none => exact Pulse.idle
  | some o =>
    have b := measuredGuard (List.mem_of_getElem? h)
    exact tileGuard b.1 b.2 room

end Gacs.Paper.Uniform.Live.Recover.Test

