module

public import Gacs.Paper.Uniform.LiveRecoverTrack

/-! §19.5. A finite sequence of equal-price instruction slots. The operand and destination in each slot are fixed by its index and the public size data. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Test
open Gacs.Strong (Word)
open Twelve Parity
variable {H s i j t a n u m b k r l : ℕ} {x : Parity.Trace}
set_option synthInstance.maxSize 1024

namespace Album
variable {α : Type}

def play (cost : ℕ) (code : α → Job) (l : List α) :=
  stagesOf cost fun k => (l[k]?.map code).getD (fun _ _ => {})

def Reads (H : ℕ) (x : Trace) (t cost : ℕ) (code : α → Job) (l : List α) :=
  Plays H x t (l.length*cost) (play cost code l)

variable {code : α → Job} {l r : List α} {c : ℕ}

theorem split (h : Reads H x t c code (l++r)) (pos : 0 < c) :
    Reads H x t c code l ∧ Reads H x (t+l.length*c) c code r := by
  unfold Reads at *
  rw [List.length_append,add_mul] at h
  constructor
  · have a := h.block (g:=play c code l) (u:=0) (v:=l.length*c) (by omega) (by
      intro z hz
      have f := (Nat.div_lt_iff_lt_mul pos).mpr hz
      rw [zero_add,play,play,stagesOf,stagesOf,List.getElem?_append_left f])
    rwa [Nat.add_zero] at a
  apply h.block (u:=l.length*c) le_rfl
  intro z _
  rw [play,play,stagesOf,stagesOf,Nat.mul_comm l.length c,
    Nat.mul_add_div pos,Nat.mul_add_mod,List.getElem?_append_right (Nat.le_add_right l.length (z/c)),Nat.add_sub_cancel_left]

theorem single {a : α} (h : Reads H x t c code [a]) :
    Plays H x t c (code a) := by
  have v : Plays H x (instant t c 0) c (code a) := by
    exact part (n:=1) (m:=c) (f:=fun k => ([a][k]?.map code).getD (fun _ _ => {})) h
      (by decide : 0 < 1)
  simpa only [instant,zero_mul,Nat.add_zero] using v

end Album

end Gacs.Paper.Uniform.Live.Recover.Test

